module
import RePPL.Ch.Meaning.Safe.Reading
public meta import RePPL.Ch.Meaning.Safe.Tactic
public meta import RePPL.Inference.Marginal.Frame.Settle
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Marginal.Network.Fit
public import RePPL.Distributions.Functions.List.Place
public import RePPL.Inference.Marginal.Frame.Restate
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

/-!
# A node of a network at a fixed place

A scalar variable of a program whose state is a network reads one node. That
read is `placeOf index` of the nodes: their entry at `index`, written so the
reader of affine functions of the nodes reads it.
-/

namespace RePPL.Inference.Marginal.Network

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Inference.Marginal
open RePPL.Ch.Meaning.Space.Append (joinOf)
open RePPL.Distributions.Functions.List (reals entryAlongFn entryAlongFn_reals reals_length placeFn placeFn_pure
  placeFn_reals)
open RePPL.Distributions.GaussianVector.NetworkLaw (listCarrier)
open RePPL.Inference.Marginal.Distributions.GaussianVector (Nodes Rows rowsOf rowsCarrier frontOf frontOf_pure
  frontOf_safe frontOf_eval onto onto_safe frontGiven frontGiven_safe meaning_frontGiven fitAt length_fitAt)
open Probability.Analysis.Gaussian (entry)
open Probability.Measure.Real (Carrier)

/-- The node at `index`, zero past the last node. -/
@[reducible] def placeOf (index : Nat) : Val [Nodes] (.real .all) :=
  ch% nodes ⊢ (placeFn index) nodes

theorem placeOf_pure (index : Nat) : Syntax.Core.Pure (placeOf index) :=
  Bool.and_eq_true_iff.mpr ⟨placeFn_pure index, rfl⟩

theorem placeOf_safe (index : Nat) : Safe (placeOf index) Measure.Set.univ :=
  Safe.of_pure (placeOf_pure index) _

theorem placeOf_apply (index : Nat) (safe : Safe (placeOf index) Measure.Set.univ)
    (nodes : (space Nodes).Carrier) :
    (Safe.Meaning.meaning (placeOf index) safe (nodes, ())).val =
      entry (reals (Space.Comparison.toAtomic listCarrier nodes)) index := by
  have read := RePPL.Ch.Meaning.Safe.FirstOrder.toAtomic_meaning
    (Ch.Carrier.Space.FirstOrderContext.cons (context := []) listCarrier True.intro)
    (.real .all) (placeOf index) (placeOf_pure index) safe (nodes, ())
  refine (congrArg Subtype.val read).trans ?_
  show ((placeOf index).eval Ch.Carrier.Base.base (placeOf_pure index)
    (Space.Comparison.toAtomic listCarrier nodes, ())).val = _
  simp only [placeOf, phrase_eval, Var.get]
  exact placeFn_reals index _ _ _

theorem entryOf_apply (safe : Safe entryOf Measure.Set.univ) (front grown : (space Nodes).Carrier) :
    (Safe.Meaning.meaning entryOf safe (grown, front, ())).val =
      entry (reals (Space.Comparison.toAtomic listCarrier grown))
        (reals (Space.Comparison.toAtomic listCarrier front)).length := by
  have pair : Ch.Carrier.Space.FirstOrderContext [Nodes, Nodes] :=
    ⟨listCarrier, listCarrier, True.intro⟩
  have read := RePPL.Ch.Meaning.Safe.FirstOrder.toAtomic_meaning pair (.real .all) entryOf rfl
    safe (grown, front, ())
  refine (congrArg Subtype.val read).trans ?_
  show (entryOf.eval Ch.Carrier.Base.base rfl
    (Space.Comparison.toAtomic listCarrier grown, Space.Comparison.toAtomic listCarrier front, ())).val = _
  simp only [entryOf, phrase_eval, Var.get]
  rw [entryAlongFn_reals, ← reals_length]

theorem entry_min (values : List Carrier) (count : Nat) :
    entry values (min count values.length) = entry values count := by
  unfold entry
  rcases Nat.le_total count values.length with within | past
  · rw [Nat.min_eq_left within]
  · rw [Nat.min_eq_right past, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (Nat.le_refl _), List.getElem?_eq_none past]

theorem entry_take (values : List Carrier) {index count : Nat} (within : index < count) :
    entry (values.take count) index = entry values index := by
  unfold entry
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt within]

section Settled

variable {L Δ : Ctx}

theorem meaning_of_var {context : Ctx} {ty : Ty} {value : Val context ty} {boundVar : Var context ty}
    (same : value = .var boundVar) (safe : Safe value Measure.Set.univ)
    (input : (environment context).Carrier) :
    Safe.Meaning.meaning value safe input = Space.Types.lookup boundVar input := by
  subst same
  exact Safe.Values.var_apply _ _ _

def placing {context : Ctx} (nodes : Var context Nodes) : Substitution [Nodes] context := fun
  | .head => .var nodes

theorem placing_safe {context : Ctx} (nodes : Var context Nodes) :
    ∀ {ty : Ty} (boundVar : Var [Nodes] ty), Safe (placing nodes boundVar) Measure.Set.univ := fun
  | .head => Safe.var _

/-- Extracts the `index`-th scalar coordinate from a drawn Gaussian belief-network
state vector `nodes` during conditional readback.

The read of `placeOf index` at a variable `nodes` of type `Nodes` (`List ℝ`). -/
def placeAt {context : Ctx} (index : Nat) (nodes : Var context Nodes) : Val context (.real .all) :=
  (placeOf index).subst (placing nodes)

theorem placeAt_safe {context : Ctx} (index : Nat) (nodes : Var context Nodes) :
    Safe (placeAt index nodes) Measure.Set.univ :=
  Safe.subst _ _ (placing_safe nodes) (placeOf_safe index)

theorem placing_admits {context : Ctx} (nodes : Var context Nodes) :
    Substitution.Admits (placing nodes) := fun boundVar total => by
  cases boundVar with
  | head => exact total
  | tail rest => nomatch rest

theorem placeAt_pure {context : Ctx} (index : Nat) (nodes : Var context Nodes) :
    Syntax.Core.Pure (placeAt index nodes) :=
  Phrase.admitted_subst (placeOf index) (placing_admits nodes) (placeOf_pure index)

theorem placeAt_apply {context : Ctx} (index : Nat) (nodes : Var context Nodes)
    (safe : Safe (placeAt index nodes) Measure.Set.univ) (input : (environment context).Carrier) :
    (Safe.Meaning.meaning (placeAt index nodes) safe input).val =
      entry (reals (Space.Comparison.toAtomic listCarrier (Space.Types.lookup nodes input))) index :=
  (congrArg Subtype.val
    (Safe.Meaning.subst_at (placeOf index) (placeOf_safe index) (placing nodes) (placing_safe nodes)
      safe input (Space.Types.lookup nodes input, ()) fun
      | .head => Safe.Values.var_apply _ _ _)).trans
    (placeOf_apply index _ _)

/-- A node read at a place, under a substitution that sends the nodes to a
variable, is the node at that place of the variable. -/
theorem placeAt_subst {context context' : Ctx} (index : Nat) (nodes : Var context Nodes)
    (substitution : Substitution context context') (nodes' : Var context' Nodes)
    (same : substitution nodes = .var nodes')
    (safe : Safe ((placeAt index nodes).subst substitution) Measure.Set.univ)
    (safe' : Safe (placeAt index nodes') Measure.Set.univ) (input : (environment context').Carrier) :
    Safe.Meaning.meaning ((placeAt index nodes).subst substitution) safe input =
      Safe.Meaning.meaning (placeAt index nodes') safe' input := by
  refine Subtype.ext ?_
  rw [placeAt_apply]
  have fused : (placeAt index nodes).subst substitution =
      (placeOf index).subst (Substitution.comp (placing nodes) substitution) := Phrase.subst_comp _ _ _
  have image : (Substitution.comp (placing nodes) substitution) (.head : Var [Nodes] Nodes) = .var nodes' := same
  revert safe
  rw [fused]
  intro safe
  refine (congrArg Subtype.val
    (Safe.Meaning.subst_at (placeOf index) (placeOf_safe index) (Substitution.comp (placing nodes) substitution)
      (fun
        | .head => image ▸ Safe.var _)
      safe input (Space.Types.lookup nodes' input, ()) fun
      | .head => meaning_of_var image _ _)).trans
    (placeOf_apply index _ _)

/-- A node read at a place, under a substitution that sends the nodes to a
variable, is the read at that variable: the two phrases are one. -/
theorem placeAt_subst_eq {context context' : Ctx} (index : Nat) (nodes : Var context Nodes)
    (substitution : Substitution context context') (nodes' : Var context' Nodes)
    (same : substitution nodes = .var nodes') :
    (placeAt index nodes).subst substitution = placeAt index nodes' := by
  have fused : (placeAt index nodes).subst substitution =
      (placeOf index).subst (Substitution.comp (placing nodes) substitution) := Phrase.subst_comp _ _ _
  have images : (Substitution.comp (placing nodes) substitution : Substitution [Nodes] context') =
      (placing nodes' : Substitution [Nodes] context') := by
    funext ty boundVar
    cases boundVar with
    | head => exact same
    | tail rest => nomatch rest
  rw [fused, images]
  rfl

/-- A node read at a place, renamed along `contextMap`, is the read at the
renamed variable: the two phrases are equal without unfolding `placeAt`. -/
theorem placeAt_rename_eq {context context' : Ctx} (index : Nat) (nodes : Var context Nodes)
    (contextMap : Renaming context context') :
    (placeAt index nodes).rename contextMap = placeAt index (contextMap nodes) := by
  have fused : (placeAt index nodes).rename contextMap =
      (placeOf index).subst (Substitution.rename (placing nodes) contextMap) := Phrase.rename_subst _ _ _
  have images : (Substitution.rename (placing nodes) contextMap : Substitution [Nodes] context') =
      (placing (contextMap nodes) : Substitution [Nodes] context') := by
    funext ty boundVar
    cases boundVar with
    | head => rfl
    | tail rest => nomatch rest
  rw [fused, images]
  rfl

/-- The entry a grown network added past its old nodes, with the old nodes
settled as the first `count` of the grown ones, is the node at `count`. -/
theorem entry_grown (count : Nat) {point : Val (L ++ Δ) Nodes} (pointSafe : Safe point Measure.Set.univ)
    (index : Var (L ++ Δ) Nodes) (given : Substitution [Nodes, Nodes] (Nodes :: (L ++ Δ)))
    (givenSafe : ∀ {ty : Ty} (boundVar : Var [Nodes, Nodes] ty), Safe (given boundVar) Measure.Set.univ)
    (grown : given .head = .var (.tail index)) (nodes : given (.tail .head) = .var .head)
    (safe : Safe ((entryOf.subst given).subst (Point.settled point)) Measure.Set.univ)
    (safe' : Safe (placeAt count index) Measure.Set.univ) (input : (environment (L ++ Δ)).Carrier)
    (takes : reals (Space.Comparison.toAtomic listCarrier (Safe.Meaning.meaning point pointSafe input)) =
      (reals (Space.Comparison.toAtomic listCarrier (Space.Types.lookup index input))).take count) :
    Safe.Meaning.meaning ((entryOf.subst given).subst (Point.settled point)) safe input =
      Safe.Meaning.meaning (placeAt count index) safe' input := by
  refine Subtype.ext ?_
  rw [placeAt_apply]
  refine (congrArg Subtype.val ((Restate.meaning_settled pointSafe (entryOf.subst given)
    (Safe.subst _ _ givenSafe entryOf_safe) safe input).trans
    (Safe.Meaning.subst_at entryOf entryOf_safe given givenSafe _ _
      (Space.Types.lookup index input, Safe.Meaning.meaning point pointSafe input, ()) fun
      | .head => meaning_of_var grown _ _
      | .tail .head => meaning_of_var nodes _ _))).trans ?_
  rw [entryOf_apply, takes, List.length_take]
  exact entry_min _ _

/-- A node of the old nodes, settled as the first `count` of the grown ones,
is the grown network's node at the same place. -/
theorem place_kept (count : Nat) {index' : Nat} (within : index' < count) {point : Val (L ++ Δ) Nodes}
    (pointSafe : Safe point Measure.Set.univ) (index : Var (L ++ Δ) Nodes)
    (safe : Safe ((placeAt index' (.head : Var (Nodes :: (L ++ Δ)) Nodes)).subst (Point.settled point))
      Measure.Set.univ)
    (safe' : Safe (placeAt index' index) Measure.Set.univ) (input : (environment (L ++ Δ)).Carrier)
    (takes : reals (Space.Comparison.toAtomic listCarrier (Safe.Meaning.meaning point pointSafe input)) =
      (reals (Space.Comparison.toAtomic listCarrier (Space.Types.lookup index input))).take count) :
    Safe.Meaning.meaning ((placeAt index' (.head : Var (Nodes :: (L ++ Δ)) Nodes)).subst
        (Point.settled point)) safe input =
      Safe.Meaning.meaning (placeAt index' index) safe' input := by
  refine Subtype.ext ?_
  rw [placeAt_apply]
  refine (congrArg Subtype.val (Restate.meaning_settled pointSafe _ (placeAt_safe index' .head) safe
    input)).trans ?_
  rw [placeAt_apply]
  show entry (reals (Space.Comparison.toAtomic listCarrier (Safe.Meaning.meaning point pointSafe input)))
    index' = _
  rw [takes]
  exact entry_take _ within

theorem frontOf_apply (safe : Safe frontOf Measure.Set.univ) (rows : (space Rows).Carrier)
    (nodes : (space Nodes).Carrier) :
    reals (Space.Comparison.toAtomic listCarrier (Safe.Meaning.meaning frontOf safe ((rows, nodes), ()))) =
      (reals (Space.Comparison.toAtomic listCarrier nodes)).take (rowsOf rows).length := by
  have carried := Safe.FirstOrder.toAtomic_meaning
    (Carrier.Space.FirstOrderContext.cons (context := [])
      (Syntax.FirstOrder.product rowsCarrier listCarrier) True.intro)
    listCarrier frontOf frontOf_pure safe ((rows, nodes), ())
  rw [carried]
  exact frontOf_eval _ _

/-- What a `growFit count` conditional returns: the first `count` of the child's nodes. -/
@[reducible] def fronted (count : Nat) : Val [.product Rows Nodes] Nodes :=
  frontOf.subst (onto (frontGiven count))

theorem fronted_safe (count : Nat) : Safe (fronted count) Measure.Set.univ :=
  Safe.subst _ _ (onto_safe (frontGiven_safe count)) frontOf_safe

/-- The point a `growFit count` conditional settles its cell at: the first
`count` of the child's nodes. -/
theorem front_takes (count : Nat) {param : Ty} {family : DrawFamily (.product Rows Nodes) Nodes}
    {place : Val Δ param} {statistic : Val (param :: L) (.product Rows Nodes)}
    (index : Var (L ++ Δ) Nodes)
    (pointSafe : Safe (Point.pointOf (⟨.product Rows Nodes, family, param, place, statistic⟩ : Cell Δ L Nodes)
      (frontOf.subst (onto (frontGiven count)))) Measure.Set.univ)
    (placeSafe : Safe place Measure.Set.univ) (statisticSafe : Safe statistic Measure.Set.univ)
    (latent : (environment L).Carrier) (residual : (environment Δ).Carrier)
    (child : (Safe.Meaning.meaning statistic statisticSafe
        (Safe.Meaning.meaning place placeSafe residual, latent)).2 =
      Space.Types.lookup index (joinOf (Γ₀ := Δ) L (latent, residual))) :
    reals (Space.Comparison.toAtomic listCarrier
        (Safe.Meaning.meaning (Point.pointOf (⟨.product Rows Nodes, family, param, place, statistic⟩ : Cell Δ L Nodes)
          (frontOf.subst (onto (frontGiven count)))) pointSafe (joinOf (Γ₀ := Δ) L (latent, residual)))) =
      (reals (Space.Comparison.toAtomic listCarrier
        (Space.Types.lookup index (joinOf (Γ₀ := Δ) L (latent, residual))))).take count := by
  have resultSafe := fronted_safe count
  rw [Point.meaning_pointOf (cell := ⟨.product Rows Nodes, family, param, place, statistic⟩) resultSafe
    placeSafe statisticSafe latent residual]
  show reals (Space.Comparison.toAtomic listCarrier (Safe.Meaning.meaning _ resultSafe
    (Safe.Meaning.meaning statistic statisticSafe (Safe.Meaning.meaning place placeSafe residual, latent),
      ()))) = _
  generalize Safe.Meaning.meaning statistic statisticSafe
    (Safe.Meaning.meaning place placeSafe residual, latent) = given at child
  obtain ⟨rows, nodes⟩ := given
  rw [Safe.Meaning.subst_at frontOf frontOf_safe _ (onto_safe (frontGiven_safe count)) resultSafe
    ((rows, nodes), ()) ((fitAt count rows, nodes), ()) fun
    | .head => meaning_frontGiven count rows nodes]
  rw [frontOf_apply, length_fitAt]
  exact congrArg (fun value => (reals (Space.Comparison.toAtomic listCarrier value)).take count) child

/-- The statistic a chain gives its conditional's cell, a place paired with
the child, has the child for its second part. -/
theorem pair_child {param : Ty} (first : Val (param :: L) Rows) (child : Var L Nodes)
    (safe : Safe (Phrase.pair first (.var (.tail child))) Measure.Set.univ)
    (firstSafe : Safe first Measure.Set.univ) (placed : (space param).Carrier)
    (latent : (environment L).Carrier) (residual : (environment Δ).Carrier) :
    (Safe.Meaning.meaning (Phrase.pair first (.var (.tail child))) safe (placed, latent)).2 =
      Space.Types.lookup (RePPL.Ch.Syntax.Binding.Append.inFront (Δ := Δ) child)
        (joinOf (Γ₀ := Δ) L (latent, residual)) := by
  rw [Safe.Rules.pair_apply first _ safe firstSafe (Safe.var _), RePPL.Ch.Meaning.Space.Append.lookup_inFront,
    RePPL.Ch.Meaning.Space.Append.frontOf_joinOf]
  exact Safe.Values.var_apply _ _ _

section Grown

variable {family : DrawFamily (.product Rows Nodes) Nodes} {place : Val Δ Rows}

/-- The cell a `growFit` extension leaves for the old nodes: the conditional
at its place paired with the child. -/
abbrev frontCell (family : DrawFamily (.product Rows Nodes) Nodes) (place : Val Δ Rows)
    (child : Var L Nodes) : Cell Δ L Nodes :=
  ⟨.product Rows Nodes, family, Rows, place, .pair (.var .head) (.var (.tail child))⟩

theorem frontCell_takes (count : Nat) (child : Var L Nodes) (placeSafe : Safe place Measure.Set.univ)
    (pointSafe : Safe (Point.pointOf (frontCell family place child) (fronted count)) Measure.Set.univ)
    (latent : (environment L).Carrier) (residual : (environment Δ).Carrier) :
    reals (Space.Comparison.toAtomic listCarrier
        (Safe.Meaning.meaning (Point.pointOf (frontCell family place child) (fronted count)) pointSafe
          (joinOf (Γ₀ := Δ) L (latent, residual)))) =
      (reals (Space.Comparison.toAtomic listCarrier
        (Space.Types.lookup (RePPL.Ch.Syntax.Binding.Append.inFront (Δ := Δ) child)
          (joinOf (Γ₀ := Δ) L (latent, residual))))).take count :=
  front_takes count _ pointSafe placeSafe (Safe.pair (Safe.var _) (Safe.var _)) latent residual
    (pair_child (.var .head) child _ (Safe.var _) _ latent residual)

/-- After a `growFit count` extension, reading the new node from the frame
without the old nodes gives the node at position `count`. -/
theorem grown_entry (count : Nat) (child : Var L Nodes)
    (given : Substitution [Nodes, Nodes] (Nodes :: (L ++ Δ)))
    (grown : given .head = .var (.tail (RePPL.Ch.Syntax.Binding.Append.inFront (Δ := Δ) child)))
    (nodes : given (.tail .head) = .var .head) (placeSafe : Safe place Measure.Set.univ)
    (safe : Safe ((entryOf.subst given).subst
      (Point.settled (Point.pointOf (frontCell family place child) (fronted count)))) Measure.Set.univ)
    (safe' : Safe (placeAt count (RePPL.Ch.Syntax.Binding.Append.inFront (Δ := Δ) child)) Measure.Set.univ)
    (latent : (environment L).Carrier) (residual : (environment Δ).Carrier) :
    Safe.Meaning.meaning ((entryOf.subst given).subst
        (Point.settled (Point.pointOf (frontCell family place child) (fronted count)))) safe
        (joinOf (Γ₀ := Δ) L (latent, residual)) =
      Safe.Meaning.meaning (placeAt count (RePPL.Ch.Syntax.Binding.Append.inFront (Δ := Δ) child)) safe'
        (joinOf (Γ₀ := Δ) L (latent, residual)) :=
  have pointSafe := Point.pointOf_safe (cell := frontCell family place child) (fronted_safe count) placeSafe
    (Safe.pair (Safe.var _) (Safe.var _))
  entry_grown count pointSafe _ given
    (fun
      | .head => grown ▸ Safe.var _
      | .tail .head => nodes ▸ Safe.var _)
    grown nodes safe safe' _ (frontCell_takes count child placeSafe pointSafe latent residual)

/-- Reading an old node from the frame without the old nodes gives the node at
the same position in the extended network. -/
theorem kept_place (count : Nat) {index : Nat} (within : index < count) (child : Var L Nodes)
    (placeSafe : Safe place Measure.Set.univ)
    (safe : Safe ((placeAt index (.head : Var (Nodes :: (L ++ Δ)) Nodes)).subst
      (Point.settled (Point.pointOf (frontCell family place child) (fronted count)))) Measure.Set.univ)
    (safe' : Safe (placeAt index (RePPL.Ch.Syntax.Binding.Append.inFront (Δ := Δ) child)) Measure.Set.univ)
    (latent : (environment L).Carrier) (residual : (environment Δ).Carrier) :
    Safe.Meaning.meaning ((placeAt index (.head : Var (Nodes :: (L ++ Δ)) Nodes)).subst
        (Point.settled (Point.pointOf (frontCell family place child) (fronted count)))) safe
        (joinOf (Γ₀ := Δ) L (latent, residual)) =
      Safe.Meaning.meaning (placeAt index (RePPL.Ch.Syntax.Binding.Append.inFront (Δ := Δ) child)) safe'
        (joinOf (Γ₀ := Δ) L (latent, residual)) :=
  have pointSafe := Point.pointOf_safe (cell := frontCell family place child) (fronted_safe count) placeSafe
    (Safe.pair (Safe.var _) (Safe.var _))
  place_kept count within pointSafe _ safe safe' _
    (frontCell_takes count child placeSafe pointSafe latent residual)

/-- KEPT, at a read. A node the frame read at a place of the grown nodes,
through a substitution that sends its nodes to them, is the node at that place
of the frame without the old nodes. An extension leaves the reads it keeps
under such a substitution, so this states `kept_place` at the read as the
frame holds it and no reduction is needed to apply it. -/
theorem kept_read (count : Nat) {index : Nat} (within : index < count) (child : Var L Nodes)
    {context : Ctx} (nodes : Var context Nodes) (given : Substitution context (Nodes :: (L ++ Δ)))
    (same : given nodes = .var .head) (placeSafe : Safe place Measure.Set.univ)
    (safe : Safe (((placeAt index nodes).subst given).subst
      (Point.settled (Point.pointOf (frontCell family place child) (fronted count)))) Measure.Set.univ)
    (safe' : Safe (placeAt index (RePPL.Ch.Syntax.Binding.Append.inFront (Δ := Δ) child)) Measure.Set.univ)
    (latent : (environment L).Carrier) (residual : (environment Δ).Carrier) :
    Safe.Meaning.meaning (((placeAt index nodes).subst given).subst
        (Point.settled (Point.pointOf (frontCell family place child) (fronted count)))) safe
        (joinOf (Γ₀ := Δ) L (latent, residual)) =
      Safe.Meaning.meaning (placeAt index (RePPL.Ch.Syntax.Binding.Append.inFront (Δ := Δ) child)) safe'
        (joinOf (Γ₀ := Δ) L (latent, residual)) := by
  revert safe
  rw [placeAt_subst_eq index nodes given .head same]
  exact fun safe => kept_place count within child placeSafe safe safe' latent residual

/-- KEPT, for a paired state read. Restates a paired tuple of node reads across a
`Point.settled` substitution without accumulating nested substitutions. -/
theorem kept_pair {A B : Ty}
    {a : Val (Nodes :: (L ++ Δ)) A} {b : Val (Nodes :: (L ++ Δ)) B}
    {a' : Val (L ++ Δ) A} {b' : Val (L ++ Δ) B}
    {s : Substitution (Nodes :: (L ++ Δ)) (L ++ Δ)}
    (hA : ∀ (s1 : Safe (a.subst s) Measure.Set.univ) (s2 : Safe a' Measure.Set.univ)
        (latent : (environment L).Carrier) (residual : (environment Δ).Carrier),
      Safe.Meaning.meaning (a.subst s) s1 (joinOf (Γ₀ := Δ) L (latent, residual)) =
        Safe.Meaning.meaning a' s2 (joinOf (Γ₀ := Δ) L (latent, residual)))
    (hB : ∀ (s1 : Safe (b.subst s) Measure.Set.univ) (s2 : Safe b' Measure.Set.univ)
        (latent : (environment L).Carrier) (residual : (environment Δ).Carrier),
      Safe.Meaning.meaning (b.subst s) s1 (joinOf (Γ₀ := Δ) L (latent, residual)) =
        Safe.Meaning.meaning b' s2 (joinOf (Γ₀ := Δ) L (latent, residual)))
    (safe : Safe ((Phrase.pair a b).subst s) Measure.Set.univ)
    (safe' : Safe (Phrase.pair a' b') Measure.Set.univ)
    (latent : (environment L).Carrier) (residual : (environment Δ).Carrier) :
    Safe.Meaning.meaning ((Phrase.pair a b).subst s) safe (joinOf (Γ₀ := Δ) L (latent, residual)) =
      Safe.Meaning.meaning (Phrase.pair a' b') safe' (joinOf (Γ₀ := Δ) L (latent, residual)) := by
  change Safe.Meaning.meaning (Phrase.pair (a.subst s) (b.subst s)) safe _ = _
  rw [Safe.Rules.pair_apply (a.subst s) (b.subst s) safe (Safe.pair_first safe) (Safe.pair_second safe),
    Safe.Rules.pair_apply a' b' safe' (Safe.pair_first safe') (Safe.pair_second safe')]
  exact Prod.ext (hA (Safe.pair_first safe) (Safe.pair_first safe') latent residual)
    (hB (Safe.pair_second safe) (Safe.pair_second safe') latent residual)

end Grown

end Settled

section StructuralRow

open RePPL.Inference.Marginal.Linear (RowAt)
open Probability.Analysis.Gaussian (dot)
open Probability.Real.Construction.Dedekind (add sub mul neg zero one
  add_comm add_assoc add_left_comm add_zero zero_add add_neg sub_eq_add_neg add_left_cancel
  mul_comm mul_assoc mul_one one_mul mul_add add_mul mul_zero zero_mul neg_zero neg_add mul_neg
  sub_zero zero_sub ofRat_zero ofRat_one)

variable {Γ Δ : Ctx}

@[reducible] def realZero {c : Ctx} : Val c (.real .all) := ch% 0

@[reducible] def realOne {c : Ctx} : Val c (.real .all) := ch% 1

theorem realZero_safe {c : Ctx} : Safe (realZero (c := c)) Measure.Set.univ :=
  Safe.literal (.real .all) ⟨0, rfl⟩

theorem realOne_safe {c : Ctx} : Safe (realOne (c := c)) Measure.Set.univ :=
  Safe.literal (.real .all) ⟨1, rfl⟩

theorem realZero_val {c : Ctx} (safe : Safe (realZero (c := c)) Measure.Set.univ)
    (input : (environment c).Carrier) :
    (Safe.Meaning.meaning realZero safe input).val = zero := by
  rw [Safe.Rules.literal_apply]
  exact ofRat_zero

theorem realOne_val {c : Ctx} (safe : Safe (realOne (c := c)) Measure.Set.univ)
    (input : (environment c).Carrier) :
    (Safe.Meaning.meaning realOne safe input).val = one := by
  rw [Safe.Rules.literal_apply]
  exact ofRat_one

theorem listNil_reals {c : Ctx} (safe : Safe (Phrase.listNil (context := c) (element := .real .all)) Measure.Set.univ)
    (input : (environment c).Carrier) :
    reals (Space.Comparison.toAtomic listCarrier
      (Safe.Meaning.meaning Phrase.listNil safe input)) = [] := by
  rw [Safe.Rules.listNil_apply safe input]
  unfold reals
  rw [Safe.FirstOrder.FirstOrderInterpretation.toAtomic_list_decode (Syntax.FirstOrder.real .all),
    Meaning.FirstOrder.List.decode_encode]
  rfl

theorem listCons_reals {c : Ctx} {head : Val c (.real .all)} {tail : Val c Nodes}
    (safe : Safe (Phrase.listCons head tail) Measure.Set.univ)
    (headSafe : Safe head Measure.Set.univ) (tailSafe : Safe tail Measure.Set.univ)
    (input : (environment c).Carrier) :
    reals (Space.Comparison.toAtomic listCarrier
      (Safe.Meaning.meaning (Phrase.listCons head tail) safe input)) =
      (Safe.Meaning.meaning head headSafe input).val ::
        reals (Space.Comparison.toAtomic listCarrier (Safe.Meaning.meaning tail tailSafe input)) := by
  rw [Safe.Rules.listCons_apply head tail safe headSafe tailSafe input]
  unfold reals
  rw [Safe.FirstOrder.FirstOrderInterpretation.toAtomic_list_decode (Syntax.FirstOrder.real .all),
    Meaning.FirstOrder.List.decode_encode, List.map_cons,
    ← Safe.FirstOrder.FirstOrderInterpretation.toAtomic_list_decode (Syntax.FirstOrder.real .all)]
  rfl

@[reducible] def basisRow {c : Ctx} : Nat → Val c Nodes
  | 0 => .listCons realOne .listNil
  | k + 1 => .listCons realZero (basisRow k)

theorem basisRow_safe {c : Ctx} : (k : Nat) → Safe (basisRow (c := c) k) Measure.Set.univ
  | 0 => Safe.listCons realOne_safe Safe.listNil
  | k + 1 => Safe.listCons realZero_safe (basisRow_safe k)

theorem basisRow_dot {c : Ctx} : (k : Nat) → (safe : Safe (basisRow (c := c) k) Measure.Set.univ) →
    (input : (environment c).Carrier) → (xs : List Carrier) →
    dot (reals (Space.Comparison.toAtomic listCarrier (Safe.Meaning.meaning (basisRow k) safe input))) xs =
      entry xs k
  | 0, safe, input, xs => by
      rw [listCons_reals safe realOne_safe Safe.listNil input, listNil_reals, realOne_val]
      cases xs with
      | nil => rfl
      | cons x xt =>
          show add (mul one x) zero = x
          rw [one_mul, add_zero]
  | k + 1, safe, input, xs => by
      rw [listCons_reals safe realZero_safe (basisRow_safe k) input, realZero_val]
      cases xs with
      | nil => rfl
      | cons x xt =>
          show add (mul zero x) (dot _ xt) = entry xt k
          rw [zero_mul, zero_add]
          exact basisRow_dot k (basisRow_safe k) input xt

structure SumEq (a b c : Val Δ (.real .all)) : Prop where
  cSafe : Safe c Measure.Set.univ
  holds : ∀ (sA : Safe a Measure.Set.univ) (sB : Safe b Measure.Set.univ) (r : (environment Δ).Carrier),
    add (Safe.Meaning.meaning a sA r).val (Safe.Meaning.meaning b sB r).val =
      (Safe.Meaning.meaning c cSafe r).val

theorem SumEq.zero_left {b : Val Δ (.real .all)} (sB : Safe b Measure.Set.univ) :
    SumEq realZero b b where
  cSafe := sB
  holds sA sB' r := by
    rw [realZero_val, zero_add]

theorem SumEq.zero_right {a : Val Δ (.real .all)} (sA : Safe a Measure.Set.univ) :
    SumEq a realZero a where
  cSafe := sA
  holds sA' sB r := by
    rw [realZero_val, add_zero]

theorem SumEq.add_val {a b : Val Δ (.real .all)} (sA : Safe a Measure.Set.univ)
    (sB : Safe b Measure.Set.univ) :
    SumEq a b (Phrase.binary (.add rfl) a b) where
  cSafe := Safe.binary (.add rfl) sA sB
  holds sA' sB' r := by
    rw [Safe.Values.binary_apply (.add rfl) a b (Safe.binary (.add rfl) sA sB) sA sB r]
    rfl

structure NegEq (a c : Val Δ (.real .all)) : Prop where
  cSafe : Safe c Measure.Set.univ
  holds : ∀ (sA : Safe a Measure.Set.univ) (r : (environment Δ).Carrier),
    neg (Safe.Meaning.meaning a sA r).val = (Safe.Meaning.meaning c cSafe r).val

theorem NegEq.zero_val : NegEq (Δ := Δ) realZero realZero where
  cSafe := realZero_safe
  holds sA r := by
    rw [realZero_val]
    exact neg_zero

theorem NegEq.neg_val {a : Val Δ (.real .all)} (sA : Safe a Measure.Set.univ) :
    NegEq a (Phrase.unary .neg a) where
  cSafe := Safe.unary .neg sA
  holds sA' r := by
    rw [Safe.Values.unary_apply .neg a (Safe.unary .neg sA) sA r]
    rfl

structure SubEq (a b c : Val Δ (.real .all)) : Prop where
  cSafe : Safe c Measure.Set.univ
  holds : ∀ (sA : Safe a Measure.Set.univ) (sB : Safe b Measure.Set.univ) (r : (environment Δ).Carrier),
    sub (Safe.Meaning.meaning a sA r).val (Safe.Meaning.meaning b sB r).val =
      (Safe.Meaning.meaning c cSafe r).val

theorem SubEq.zero_right {a : Val Δ (.real .all)} (sA : Safe a Measure.Set.univ) :
    SubEq a realZero a where
  cSafe := sA
  holds sA' sB r := by
    rw [realZero_val, sub_zero]

theorem SubEq.zero_left {b c : Val Δ (.real .all)} (h : NegEq b c) :
    SubEq realZero b c where
  cSafe := h.cSafe
  holds sA sB r := by
    rw [realZero_val, zero_sub]
    exact h.holds sB r

theorem SubEq.sub_val {a b : Val Δ (.real .all)} (sA : Safe a Measure.Set.univ)
    (sB : Safe b Measure.Set.univ) :
    SubEq a b (Phrase.binary .sub a b) where
  cSafe := Safe.binary .sub sA sB
  holds sA' sB' r := by
    rw [Safe.Values.binary_apply .sub a b (Safe.binary .sub sA sB) sA sB r]
    rfl

structure MulEq (s a c : Val Δ (.real .all)) : Prop where
  cSafe : Safe c Measure.Set.univ
  holds : ∀ (sS : Safe s Measure.Set.univ) (sA : Safe a Measure.Set.univ) (r : (environment Δ).Carrier),
    mul (Safe.Meaning.meaning s sS r).val (Safe.Meaning.meaning a sA r).val =
      (Safe.Meaning.meaning c cSafe r).val

theorem MulEq.zero_right {s : Val Δ (.real .all)} : MulEq s realZero realZero where
  cSafe := realZero_safe
  holds sS sA r := by
    rw [realZero_val]
    exact mul_zero _

theorem MulEq.zero_left {a : Val Δ (.real .all)} : MulEq realZero a realZero where
  cSafe := realZero_safe
  holds sS sA r := by
    rw [realZero_val]
    exact zero_mul _

theorem MulEq.one_right {s : Val Δ (.real .all)} (sS : Safe s Measure.Set.univ) :
    MulEq s realOne s where
  cSafe := sS
  holds sS' sA r := by
    rw [realOne_val, mul_one]

theorem MulEq.one_left {a : Val Δ (.real .all)} (sA : Safe a Measure.Set.univ) :
    MulEq realOne a a where
  cSafe := sA
  holds sS sA' r := by
    rw [realOne_val, one_mul]

theorem MulEq.mul_val {s a : Val Δ (.real .all)} (sS : Safe s Measure.Set.univ)
    (sA : Safe a Measure.Set.univ) :
    MulEq s a (Phrase.binary (.mul rfl) s a) where
  cSafe := Safe.binary (.mul rfl) sS sA
  holds sS' sA' r := by
    rw [Safe.Values.binary_apply (.mul rfl) s a (Safe.binary (.mul rfl) sS sA) sS sA r]
    rfl

structure RowsAdd (a b c : Val Δ Nodes) : Prop where
  cSafe : Safe c Measure.Set.univ
  holds : ∀ (sA : Safe a Measure.Set.univ) (sB : Safe b Measure.Set.univ)
      (r : (environment Δ).Carrier) (xs : List Carrier),
    add (dot (reals (Space.Comparison.toAtomic listCarrier (Safe.Meaning.meaning a sA r))) xs)
        (dot (reals (Space.Comparison.toAtomic listCarrier (Safe.Meaning.meaning b sB r))) xs) =
      dot (reals (Space.Comparison.toAtomic listCarrier (Safe.Meaning.meaning c cSafe r))) xs

theorem RowsAdd.nil_left {b : Val Δ Nodes} (sB : Safe b Measure.Set.univ) :
    RowsAdd Phrase.listNil b b where
  cSafe := sB
  holds sA sB' r xs := by
    rw [listNil_reals]
    show add zero _ = _
    rw [zero_add]

theorem RowsAdd.nil_right {a : Val Δ Nodes} (sA : Safe a Measure.Set.univ) :
    RowsAdd a Phrase.listNil a where
  cSafe := sA
  holds sA' sB r xs := by
    rw [listNil_reals]
    show add _ zero = _
    rw [add_zero]

theorem RowsAdd.cons {ah bh cHead : Val Δ (.real .all)} {at_ bt ct : Val Δ Nodes}
    (hHead : SumEq ah bh cHead) (hTail : RowsAdd at_ bt ct) :
    RowsAdd (Phrase.listCons ah at_) (Phrase.listCons bh bt) (Phrase.listCons cHead ct) where
  cSafe := Safe.listCons hHead.cSafe hTail.cSafe
  holds sA sB r xs := by
    rw [listCons_reals sA sA.listCons_head sA.listCons_tail r,
      listCons_reals sB sB.listCons_head sB.listCons_tail r,
      listCons_reals (Safe.listCons hHead.cSafe hTail.cSafe) hHead.cSafe hTail.cSafe r]
    cases xs with
    | nil =>
        show add zero zero = zero
        exact add_zero zero
    | cons x xt =>
        show add (add (mul _ x) (dot _ xt)) (add (mul _ x) (dot _ xt)) = add (mul _ x) (dot _ xt)
        rw [← hHead.holds sA.listCons_head sB.listCons_head r,
          ← hTail.holds sA.listCons_tail sB.listCons_tail r xt, add_mul]
        rw [add_assoc, ← add_assoc (dot _ xt), add_comm (dot _ xt) (mul _ x), add_assoc (mul _ x),
          ← add_assoc]

structure RowsNeg (a c : Val Δ Nodes) : Prop where
  cSafe : Safe c Measure.Set.univ
  holds : ∀ (sA : Safe a Measure.Set.univ) (r : (environment Δ).Carrier) (xs : List Carrier),
    neg (dot (reals (Space.Comparison.toAtomic listCarrier (Safe.Meaning.meaning a sA r))) xs) =
      dot (reals (Space.Comparison.toAtomic listCarrier (Safe.Meaning.meaning c cSafe r))) xs

theorem RowsNeg.nil : RowsNeg (Δ := Δ) Phrase.listNil Phrase.listNil where
  cSafe := Safe.listNil
  holds sA r xs := by
    rw [listNil_reals]
    exact neg_zero

theorem RowsNeg.cons {ah cHead : Val Δ (.real .all)} {at_ ct : Val Δ Nodes}
    (hHead : NegEq ah cHead) (hTail : RowsNeg at_ ct) :
    RowsNeg (Phrase.listCons ah at_) (Phrase.listCons cHead ct) where
  cSafe := Safe.listCons hHead.cSafe hTail.cSafe
  holds sA r xs := by
    rw [listCons_reals sA sA.listCons_head sA.listCons_tail r,
      listCons_reals (Safe.listCons hHead.cSafe hTail.cSafe) hHead.cSafe hTail.cSafe r]
    cases xs with
    | nil => exact neg_zero
    | cons x xt =>
        show neg (add (mul _ x) (dot _ xt)) = add (mul _ x) (dot _ xt)
        rw [neg_add, ← hHead.holds sA.listCons_head r,
          ← hTail.holds sA.listCons_tail r xt, mul_comm (neg _) x, mul_neg, mul_comm x]

structure RowsSub (a b c : Val Δ Nodes) : Prop where
  cSafe : Safe c Measure.Set.univ
  holds : ∀ (sA : Safe a Measure.Set.univ) (sB : Safe b Measure.Set.univ)
      (r : (environment Δ).Carrier) (xs : List Carrier),
    sub (dot (reals (Space.Comparison.toAtomic listCarrier (Safe.Meaning.meaning a sA r))) xs)
        (dot (reals (Space.Comparison.toAtomic listCarrier (Safe.Meaning.meaning b sB r))) xs) =
      dot (reals (Space.Comparison.toAtomic listCarrier (Safe.Meaning.meaning c cSafe r))) xs

theorem RowsSub.nil_right {a : Val Δ Nodes} (sA : Safe a Measure.Set.univ) :
    RowsSub a Phrase.listNil a where
  cSafe := sA
  holds sA' sB r xs := by
    rw [listNil_reals]
    show sub _ zero = _
    rw [sub_zero]

theorem RowsSub.nil_left {b c : Val Δ Nodes} (h : RowsNeg b c) :
    RowsSub Phrase.listNil b c where
  cSafe := h.cSafe
  holds sA sB r xs := by
    rw [listNil_reals]
    show sub zero _ = _
    rw [zero_sub]
    exact h.holds sB r xs

theorem RowsSub.cons {ah bh cHead : Val Δ (.real .all)} {at_ bt ct : Val Δ Nodes}
    (hHead : SubEq ah bh cHead) (hTail : RowsSub at_ bt ct) :
    RowsSub (Phrase.listCons ah at_) (Phrase.listCons bh bt) (Phrase.listCons cHead ct) where
  cSafe := Safe.listCons hHead.cSafe hTail.cSafe
  holds sA sB r xs := by
    rw [listCons_reals sA sA.listCons_head sA.listCons_tail r,
      listCons_reals sB sB.listCons_head sB.listCons_tail r,
      listCons_reals (Safe.listCons hHead.cSafe hTail.cSafe) hHead.cSafe hTail.cSafe r]
    cases xs with
    | nil =>
        show sub zero zero = zero
        exact sub_zero zero
    | cons x xt =>
        show sub (add (mul _ x) (dot _ xt)) (add (mul _ x) (dot _ xt)) = add (mul _ x) (dot _ xt)
        rw [← hHead.holds sA.listCons_head sB.listCons_head r,
          ← hTail.holds sA.listCons_tail sB.listCons_tail r xt,
          sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_mul,
          mul_comm (neg _) x, mul_neg, mul_comm x]
        rw [add_assoc, ← add_assoc (dot _ xt), add_comm (dot _ xt) (neg (mul _ x)),
          add_assoc (neg (mul _ x)), ← add_assoc]

structure RowsScale (s : Val Δ (.real .all)) (a c : Val Δ Nodes) : Prop where
  cSafe : Safe c Measure.Set.univ
  holds : ∀ (sS : Safe s Measure.Set.univ) (sA : Safe a Measure.Set.univ)
      (r : (environment Δ).Carrier) (xs : List Carrier),
    mul (Safe.Meaning.meaning s sS r).val
        (dot (reals (Space.Comparison.toAtomic listCarrier (Safe.Meaning.meaning a sA r))) xs) =
      dot (reals (Space.Comparison.toAtomic listCarrier (Safe.Meaning.meaning c cSafe r))) xs

theorem RowsScale.nil {s : Val Δ (.real .all)} :
    RowsScale s Phrase.listNil Phrase.listNil where
  cSafe := Safe.listNil
  holds sS sA r xs := by
    rw [listNil_reals]
    exact mul_zero _

theorem RowsScale.cons {s ah cHead : Val Δ (.real .all)} {at_ ct : Val Δ Nodes}
    (hHead : MulEq s ah cHead) (hTail : RowsScale s at_ ct) :
    RowsScale s (Phrase.listCons ah at_) (Phrase.listCons cHead ct) where
  cSafe := Safe.listCons hHead.cSafe hTail.cSafe
  holds sS sA r xs := by
    rw [listCons_reals sA sA.listCons_head sA.listCons_tail r,
      listCons_reals (Safe.listCons hHead.cSafe hTail.cSafe) hHead.cSafe hTail.cSafe r]
    cases xs with
    | nil => exact mul_zero _
    | cons x xt =>
        show mul _ (add (mul _ x) (dot _ xt)) = add (mul _ x) (dot _ xt)
        rw [mul_add, ← mul_assoc, hHead.holds sS sA.listCons_head r,
          hTail.holds sS sA.listCons_tail r xt]

theorem ResidualOf.literal {b : Frame Δ Γ} {ty : Ty} (form : LiteralForm .top ty)
    (value : form.Carrier) :
    ResidualOf b (Phrase.literal form value) (Phrase.literal form value) where
  srcSafe := Safe.literal form value
  resSafe := Safe.literal form value
  same _ _ _ := by
    rw [Safe.Rules.literal_apply, Safe.Rules.literal_apply]

private theorem lookup_inBack_joinOf : (L : Ctx) → {ty : Ty} → (w : Var Δ ty) →
    (latent : (environment L).Carrier) → (residual : (environment Δ).Carrier) →
    Space.Types.lookup (RePPL.Ch.Syntax.Binding.Append.inBack L w)
      (joinOf (Γ₀ := Δ) L (latent, residual)) =
      Space.Types.lookup w residual
  | [], _, _, _, _ => rfl
  | _ :: rest, _, w, latent, residual => lookup_inBack_joinOf rest w latent.2 residual

theorem ResidualOf.var {b : Frame Δ Γ} {ty : Ty} (v : Var Γ ty) (w : Var Δ ty)
    (hRead : b.reads.subst v = Phrase.var (RePPL.Ch.Syntax.Binding.Append.inBack b.latents w)) :
    ResidualOf b (Phrase.var v) (Phrase.var w) where
  srcSafe := Safe.var v
  resSafe := Safe.var w
  same safe latent residual := by
    rw [Safe.Values.var_apply]
    change Space.Types.lookup v (b.reads.env safe.reads (latent, residual)) = _
    rw [← b.reads.lookup_env safe.reads latent residual v]
    have hSubSafe : Safe (b.reads.subst v) Measure.Set.univ := b.reads.allSafe safe.reads v
    have hEq := congrArg (fun f => f (joinOf (Γ₀ := Δ) b.latents (latent, residual)))
      (Safe.Meaning.meaning_congr hSubSafe (Safe.var _) hRead)
    refine hEq.trans ?_
    rw [Safe.Values.var_apply, lookup_inBack_joinOf b.latents w latent residual, Safe.Values.var_apply]

theorem ResidualOf.unary {b : Frame Δ Γ} {arg res : Ty} (op : UnaryOp arg res)
    {e : Val Γ arg} {e' : Val Δ arg} (h : ResidualOf b e e') :
    ResidualOf b (Phrase.unary op e) (Phrase.unary op e') where
  srcSafe := Safe.unary op h.srcSafe
  resSafe := Safe.unary op h.resSafe
  same safe latent residual := by
    rw [Safe.Values.unary_apply op e (Safe.unary op h.srcSafe) h.srcSafe,
      Safe.Values.unary_apply op e' (Safe.unary op h.resSafe) h.resSafe,
      h.same safe latent residual]

theorem ResidualOf.binary {b : Frame Δ Γ} {l r res : Ty} (op : BinaryOp l r res)
    {e₁ : Val Γ l} {e₁' : Val Δ l} {e₂ : Val Γ r} {e₂' : Val Δ r}
    (h₁ : ResidualOf b e₁ e₁') (h₂ : ResidualOf b e₂ e₂') :
    ResidualOf b (Phrase.binary op e₁ e₂) (Phrase.binary op e₁' e₂') where
  srcSafe := Safe.binary op h₁.srcSafe h₂.srcSafe
  resSafe := Safe.binary op h₁.resSafe h₂.resSafe
  same safe latent residual := by
    rw [Safe.Values.binary_apply op e₁ e₂ (Safe.binary op h₁.srcSafe h₂.srcSafe) h₁.srcSafe h₂.srcSafe,
      Safe.Values.binary_apply op e₁' e₂' (Safe.binary op h₁.resSafe h₂.resSafe) h₁.resSafe h₂.resSafe,
      h₁.same safe latent residual, h₂.same safe latent residual]

theorem ResidualOf.projectFirst {b : Frame Δ Γ} {l r : Ty}
    {e : Val Γ (.product l r)} {e' : Val Δ (.product l r)} (h : ResidualOf b e e') :
    ResidualOf b (Phrase.projectFirst e) (Phrase.projectFirst e') where
  srcSafe := Safe.projectFirst h.srcSafe
  resSafe := Safe.projectFirst h.resSafe
  same safe latent residual := by
    rw [Safe.Rules.projectFirst_apply e (Safe.projectFirst h.srcSafe) h.srcSafe,
      Safe.Rules.projectFirst_apply e' (Safe.projectFirst h.resSafe) h.resSafe,
      h.same safe latent residual]

theorem ResidualOf.projectSecond {b : Frame Δ Γ} {l r : Ty}
    {e : Val Γ (.product l r)} {e' : Val Δ (.product l r)} (h : ResidualOf b e e') :
    ResidualOf b (Phrase.projectSecond e) (Phrase.projectSecond e') where
  srcSafe := Safe.projectSecond h.srcSafe
  resSafe := Safe.projectSecond h.resSafe
  same safe latent residual := by
    rw [Safe.Rules.projectSecond_apply e (Safe.projectSecond h.srcSafe) h.srcSafe,
      Safe.Rules.projectSecond_apply e' (Safe.projectSecond h.resSafe) h.resSafe,
      h.same safe latent residual]

theorem ResidualOf.pair {b : Frame Δ Γ} {l r : Ty}
    {e₁ : Val Γ l} {e₁' : Val Δ l} {e₂ : Val Γ r} {e₂' : Val Δ r}
    (h₁ : ResidualOf b e₁ e₁') (h₂ : ResidualOf b e₂ e₂') :
    ResidualOf b (Phrase.pair e₁ e₂) (Phrase.pair e₁' e₂') where
  srcSafe := Safe.pair h₁.srcSafe h₂.srcSafe
  resSafe := Safe.pair h₁.resSafe h₂.resSafe
  same safe latent residual := by
    rw [Safe.Rules.pair_apply e₁ e₂ (Safe.pair h₁.srcSafe h₂.srcSafe) h₁.srcSafe h₂.srcSafe,
      Safe.Rules.pair_apply e₁' e₂' (Safe.pair h₁.resSafe h₂.resSafe) h₁.resSafe h₂.resSafe,
      h₁.same safe latent residual, h₂.same safe latent residual]

theorem rowAt_const {b : Frame Δ Γ} {mean : Val Γ (.real .all)} {c : Val Δ (.real .all)}
    (index : Var b.latents Nodes) (h : ResidualOf b mean c) :
    RowAt b mean (.var (RePPL.Ch.Syntax.Binding.Append.inFront (Δ := Δ) index)) c Phrase.listNil where
  meanSafe := h.srcSafe
  offsetSafe := h.resSafe
  coefficientsSafe := Safe.listNil
  readingSafe _ := Safe.var _
  reads safe latent residual := by
    rw [h.same safe latent residual, listNil_reals]
    show _ = add _ zero
    exact (add_zero _).symm

theorem rowAt_place {b : Frame Δ Γ} (v : Var Γ (.real .all)) (index : Var b.latents Nodes) (k : Nat)
    (hRead : b.reads.subst v = placeAt k (RePPL.Ch.Syntax.Binding.Append.inFront (Δ := Δ) index)) :
    RowAt b (Phrase.var v) (.var (RePPL.Ch.Syntax.Binding.Append.inFront (Δ := Δ) index))
      realZero (basisRow k) where
  meanSafe := Safe.var v
  offsetSafe := realZero_safe
  coefficientsSafe := basisRow_safe k
  readingSafe _ := Safe.var _
  reads safe latent residual := by
    rw [Safe.Values.var_apply]
    change (Space.Types.lookup v (b.reads.env safe.reads (latent, residual))).val = _
    rw [← b.reads.lookup_env safe.reads latent residual v,
      realZero_val, zero_add, basisRow_dot k (basisRow_safe k) residual, Safe.Values.var_apply]
    have hSubSafe : Safe (b.reads.subst v) Measure.Set.univ := b.reads.allSafe safe.reads v
    have hEq := congrArg (fun f => f (joinOf (Γ₀ := Δ) b.latents (latent, residual)))
      (Safe.Meaning.meaning_congr hSubSafe (placeAt_safe k _) hRead)
    refine (congrArg Subtype.val hEq).trans ?_
    exact placeAt_apply k _ (placeAt_safe k _) _

theorem rowAt_add {b : Frame Δ Γ} {e₁ e₂ : Val Γ (.real .all)}
    {reading : Val (b.latents ++ Δ) Nodes}
    {o₁ o₂ o : Val Δ (.real .all)} {c₁ c₂ c : Val Δ Nodes}
    (h₁ : RowAt b e₁ reading o₁ c₁) (h₂ : RowAt b e₂ reading o₂ c₂)
    (hOff : SumEq o₁ o₂ o) (hCoeff : RowsAdd c₁ c₂ c) :
    RowAt b (Phrase.binary (.add rfl) e₁ e₂) reading o c where
  meanSafe := Safe.binary (.add rfl) h₁.meanSafe h₂.meanSafe
  offsetSafe := hOff.cSafe
  coefficientsSafe := hCoeff.cSafe
  readingSafe := h₁.readingSafe
  reads safe latent residual := by
    rw [Safe.Values.binary_apply (.add rfl) e₁ e₂
      (Safe.binary (.add rfl) h₁.meanSafe h₂.meanSafe) h₁.meanSafe h₂.meanSafe]
    show add (Safe.Meaning.meaning e₁ h₁.meanSafe _).val (Safe.Meaning.meaning e₂ h₂.meanSafe _).val = _
    rw [h₁.reads safe latent residual, h₂.reads safe latent residual,
      ← hOff.holds h₁.offsetSafe h₂.offsetSafe residual,
      ← hCoeff.holds h₁.coefficientsSafe h₂.coefficientsSafe residual]
    rw [add_assoc, ← add_assoc (dot _ _), add_comm (dot _ _) (Safe.Meaning.meaning o₂ _ _).val,
      add_assoc (Safe.Meaning.meaning o₂ _ _).val, ← add_assoc]

theorem rowAt_sub {b : Frame Δ Γ} {e₁ e₂ : Val Γ (.real .all)}
    {reading : Val (b.latents ++ Δ) Nodes}
    {o₁ o₂ o : Val Δ (.real .all)} {c₁ c₂ c : Val Δ Nodes}
    (h₁ : RowAt b e₁ reading o₁ c₁) (h₂ : RowAt b e₂ reading o₂ c₂)
    (hOff : SubEq o₁ o₂ o) (hCoeff : RowsSub c₁ c₂ c) :
    RowAt b (Phrase.binary .sub e₁ e₂) reading o c where
  meanSafe := Safe.binary .sub h₁.meanSafe h₂.meanSafe
  offsetSafe := hOff.cSafe
  coefficientsSafe := hCoeff.cSafe
  readingSafe := h₁.readingSafe
  reads safe latent residual := by
    rw [Safe.Values.binary_apply .sub e₁ e₂
      (Safe.binary .sub h₁.meanSafe h₂.meanSafe) h₁.meanSafe h₂.meanSafe]
    show sub (Safe.Meaning.meaning e₁ h₁.meanSafe _).val (Safe.Meaning.meaning e₂ h₂.meanSafe _).val = _
    rw [h₁.reads safe latent residual, h₂.reads safe latent residual,
      ← hOff.holds h₁.offsetSafe h₂.offsetSafe residual,
      ← hCoeff.holds h₁.coefficientsSafe h₂.coefficientsSafe residual,
      sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
    rw [add_assoc, ← add_assoc (dot _ _), add_comm (dot _ _) (neg (Safe.Meaning.meaning o₂ _ _).val),
      add_assoc (neg (Safe.Meaning.meaning o₂ _ _).val), ← add_assoc]

theorem rowAt_mul_left {b : Frame Δ Γ} {s e : Val Γ (.real .all)} {s' : Val Δ (.real .all)}
    {reading : Val (b.latents ++ Δ) Nodes}
    {o₁ o : Val Δ (.real .all)} {c₁ c : Val Δ Nodes}
    (hS : ResidualOf b s s') (hE : RowAt b e reading o₁ c₁)
    (hOff : MulEq s' o₁ o) (hCoeff : RowsScale s' c₁ c) :
    RowAt b (Phrase.binary (.mul rfl) s e) reading o c where
  meanSafe := Safe.binary (.mul rfl) hS.srcSafe hE.meanSafe
  offsetSafe := hOff.cSafe
  coefficientsSafe := hCoeff.cSafe
  readingSafe := hE.readingSafe
  reads safe latent residual := by
    rw [Safe.Values.binary_apply (.mul rfl) s e
      (Safe.binary (.mul rfl) hS.srcSafe hE.meanSafe) hS.srcSafe hE.meanSafe]
    show mul (Safe.Meaning.meaning s hS.srcSafe _).val (Safe.Meaning.meaning e hE.meanSafe _).val = _
    rw [hS.same safe latent residual, hE.reads safe latent residual, mul_add,
      hOff.holds hS.resSafe hE.offsetSafe residual,
      hCoeff.holds hS.resSafe hE.coefficientsSafe residual]

theorem rowAt_mul_right {b : Frame Δ Γ} {e s : Val Γ (.real .all)} {s' : Val Δ (.real .all)}
    {reading : Val (b.latents ++ Δ) Nodes}
    {o₁ o : Val Δ (.real .all)} {c₁ c : Val Δ Nodes}
    (hE : RowAt b e reading o₁ c₁) (hS : ResidualOf b s s')
    (hOff : MulEq s' o₁ o) (hCoeff : RowsScale s' c₁ c) :
    RowAt b (Phrase.binary (.mul rfl) e s) reading o c where
  meanSafe := Safe.binary (.mul rfl) hE.meanSafe hS.srcSafe
  offsetSafe := hOff.cSafe
  coefficientsSafe := hCoeff.cSafe
  readingSafe := hE.readingSafe
  reads safe latent residual := by
    rw [Safe.Values.binary_apply (.mul rfl) e s
      (Safe.binary (.mul rfl) hE.meanSafe hS.srcSafe) hE.meanSafe hS.srcSafe]
    show mul (Safe.Meaning.meaning e hE.meanSafe _).val (Safe.Meaning.meaning s hS.srcSafe _).val = _
    rw [mul_comm, hS.same safe latent residual, hE.reads safe latent residual, mul_add,
      hOff.holds hS.resSafe hE.offsetSafe residual,
      hCoeff.holds hS.resSafe hE.coefficientsSafe residual]

theorem rowAt_neg {b : Frame Δ Γ} {e : Val Γ (.real .all)}
    {reading : Val (b.latents ++ Δ) Nodes}
    {o₁ o : Val Δ (.real .all)} {c₁ c : Val Δ Nodes}
    (hE : RowAt b e reading o₁ c₁) (hOff : NegEq o₁ o) (hCoeff : RowsNeg c₁ c) :
    RowAt b (Phrase.unary .neg e) reading o c where
  meanSafe := Safe.unary .neg hE.meanSafe
  offsetSafe := hOff.cSafe
  coefficientsSafe := hCoeff.cSafe
  readingSafe := hE.readingSafe
  reads safe latent residual := by
    rw [Safe.Values.unary_apply .neg e (Safe.unary .neg hE.meanSafe) hE.meanSafe]
    show neg (Safe.Meaning.meaning e hE.meanSafe _).val = _
    rw [hE.reads safe latent residual, neg_add,
      hOff.holds hE.offsetSafe residual, hCoeff.holds hE.coefficientsSafe residual]

theorem domainLeAll (d : Domain) : d ≤ .all := by
  cases d <;> decide

theorem rowAt_mul_left_dom {b : Frame Δ Γ} {d : Domain} {row : Domain.mulRow d .all = some .all}
    {s : Val Γ (.real d)} {e : Val Γ (.real .all)} {s' : Val Δ (.real d)}
    {reading : Val (b.latents ++ Δ) Nodes}
    {o₁ o : Val Δ (.real .all)} {c₁ c : Val Δ Nodes}
    (hS : ResidualOf b s s') (hE : RowAt b e reading o₁ c₁)
    (hOff : MulEq (Phrase.unary (.widen (domainLeAll d)) s') o₁ o)
    (hCoeff : RowsScale (Phrase.unary (.widen (domainLeAll d)) s') c₁ c) :
    RowAt b (Phrase.binary (.mul row) s e) reading o c where
  meanSafe := Safe.binary (.mul row) hS.srcSafe hE.meanSafe
  offsetSafe := hOff.cSafe
  coefficientsSafe := hCoeff.cSafe
  readingSafe := hE.readingSafe
  reads safe latent residual := by
    rw [Safe.Values.binary_apply (.mul row) s e
      (Safe.binary (.mul row) hS.srcSafe hE.meanSafe) hS.srcSafe hE.meanSafe]
    show mul (Safe.Meaning.meaning s hS.srcSafe _).val (Safe.Meaning.meaning e hE.meanSafe _).val = _
    have hWiden :
        (Safe.Meaning.meaning (Phrase.unary (.widen (domainLeAll d)) s')
          (Safe.unary (.widen (domainLeAll d)) hS.resSafe) residual).val =
          (Safe.Meaning.meaning s' hS.resSafe residual).val := by
      rw [Safe.Values.unary_apply (.widen (domainLeAll d)) s'
        (Safe.unary (.widen (domainLeAll d)) hS.resSafe) hS.resSafe]
      rfl
    rw [hS.same safe latent residual, ← hWiden, hE.reads safe latent residual, mul_add,
      hOff.holds (Safe.unary (.widen (domainLeAll d)) hS.resSafe) hE.offsetSafe residual,
      hCoeff.holds (Safe.unary (.widen (domainLeAll d)) hS.resSafe) hE.coefficientsSafe residual]

theorem rowAt_mul_right_dom {b : Frame Δ Γ} {d : Domain} {row : Domain.mulRow .all d = some .all}
    {e : Val Γ (.real .all)} {s : Val Γ (.real d)} {s' : Val Δ (.real d)}
    {reading : Val (b.latents ++ Δ) Nodes}
    {o₁ o : Val Δ (.real .all)} {c₁ c : Val Δ Nodes}
    (hE : RowAt b e reading o₁ c₁) (hS : ResidualOf b s s')
    (hOff : MulEq (Phrase.unary (.widen (domainLeAll d)) s') o₁ o)
    (hCoeff : RowsScale (Phrase.unary (.widen (domainLeAll d)) s') c₁ c) :
    RowAt b (Phrase.binary (.mul row) e s) reading o c where
  meanSafe := Safe.binary (.mul row) hE.meanSafe hS.srcSafe
  offsetSafe := hOff.cSafe
  coefficientsSafe := hCoeff.cSafe
  readingSafe := hE.readingSafe
  reads safe latent residual := by
    rw [Safe.Values.binary_apply (.mul row) e s
      (Safe.binary (.mul row) hE.meanSafe hS.srcSafe) hE.meanSafe hS.srcSafe]
    show mul (Safe.Meaning.meaning e hE.meanSafe _).val (Safe.Meaning.meaning s hS.srcSafe _).val = _
    have hWiden :
        (Safe.Meaning.meaning (Phrase.unary (.widen (domainLeAll d)) s')
          (Safe.unary (.widen (domainLeAll d)) hS.resSafe) residual).val =
          (Safe.Meaning.meaning s' hS.resSafe residual).val := by
      rw [Safe.Values.unary_apply (.widen (domainLeAll d)) s'
        (Safe.unary (.widen (domainLeAll d)) hS.resSafe) hS.resSafe]
      rfl
    rw [mul_comm, hS.same safe latent residual, ← hWiden, hE.reads safe latent residual, mul_add,
      hOff.holds (Safe.unary (.widen (domainLeAll d)) hS.resSafe) hE.offsetSafe residual,
      hCoeff.holds (Safe.unary (.widen (domainLeAll d)) hS.resSafe) hE.coefficientsSafe residual]

open RePPL.Inference.Marginal.Frame.Call (call₂ call₃)
open RePPL.Inference.Marginal.Frame.Reading (images₃ val_widen_meaning meaning_call₃)
open RePPL.Inference.Marginal.Normal (normalDensity_at normalDensity_safe)
open RePPL.Inference.Marginal.Distributions.GaussianVector (rowLikelihood)
open RePPL.Distributions.Normal.Likelihood (normalDensity)
open Probability.Real.Construction.Dedekind (neg_sub)

/-- A Gaussian measurement can compare two delayed values. If their
difference is an affine row, observe that row at zero. The positive
noise scale must be available in the residual context. -/
theorem scores_difference {b : Frame Δ Γ} {observation mean : Val Γ (.real .all)}
    {noise : Val Γ (.real .positive)} {reading : Val (b.latents ++ Δ) Nodes}
    {offset' : Val Δ (.real .all)} {coefficients' : Val Δ Nodes} {noise' : Val Δ (.real .positive)}
    {widens : _}
    (noiseRead : ResidualOf b noise noise')
    (row : RowAt b (.binary .sub mean observation) reading offset' coefficients') :
    ScoresAt b
      (Val.widen widens (normalDensity.subst (call₃ mean noise observation)))
      reading rowLikelihood
      ((seenRow.subst (call₂ realZero
        (grownRow.subst (call₃ offset' coefficients' noise')))).rename (inBack b.latents)) := by
  have atZero : ResidualOf b realZero realZero := ResidualOf.literal _ _
  have shifted := scores_residual (widens := widens) atZero noiseRead row
  have hm := Safe.binary_left row.meanSafe
  have ho := Safe.binary_right row.meanSafe
  have src := Safe.subst _ _ (images₃ hm noiseRead.srcSafe ho) normalDensity_safe
  have dst := Safe.subst _ _ (images₃ row.meanSafe noiseRead.srcSafe atZero.srcSafe) normalDensity_safe
  refine ⟨Safe.unary _ src, shifted.readingSafe, shifted.likelihoodSafe, shifted.observationSafe,
    fun safe residual latent => ?_⟩
  rw [← shifted.scores safe residual latent,
    val_widen_meaning _ _ _ src, val_widen_meaning _ _ _ dst,
    meaning_call₃ normalDensity normalDensity_safe hm noiseRead.srcSafe ho,
    meaning_call₃ normalDensity normalDensity_safe row.meanSafe noiseRead.srcSafe atZero.srcSafe,
    normalDensity_at, normalDensity_at, realZero_val, ← (SubEq.sub_val hm ho).holds hm ho]
  apply Real.NNReal.ext
  rw [Analysis.Gaussian.density_toReal, Analysis.Gaussian.density_toReal, zero_sub, neg_sub]

end StructuralRow

section FoldedSettle

open Lean Meta
open RePPL.Inference.Marginal.Frame.Settle

private meta def placeAtHandler : FoldedHandler where
  head := ``placeAt
  normalize normCtx normVar e := do
    match e.getAppFnArgs with
    | (``placeAt, #[ctx, index, nodes]) =>
        return mkApp3 e.getAppFn (← normCtx ctx) index (← normVar nodes)
    | _ => return e
  onValue value := do
    match value.getAppFnArgs with
    | (``placeAt, #[ctx, index, nodes]) =>
        let nodes' ← reduceVar nodes
        if nodes' == nodes then return none
        let rewritten := mkApp3 value.getAppFn ctx index nodes'
        return some (rewritten, ← mkExpectedTypeHint (← mkEqRefl rewritten) (← mkEq value rewritten))
    | _ => return none
  onRename srcCtx tgtCtx judgment inner contextMap := do
    match inner.getAppFnArgs with
    | (``placeAt, #[pCtx, index, nodes]) =>
        let lhs := mkApp5 (mkConst ``Phrase.rename) srcCtx judgment inner tgtCtx contextMap
        let mapped ← reduceVar (mkApp2 contextMap (mkConst ``Nodes) nodes)
        let rewritten := mkApp3 (mkConst ``placeAt) tgtCtx index mapped
        let raw := mkAppN (mkConst ``placeAt_rename_eq) #[pCtx, tgtCtx, index, nodes, contextMap]
        return some (rewritten, ← mkExpectedTypeHint raw (← mkEq lhs rewritten))
    | _ => return none
  onSubst _ tgtCtx _ inner substitution := do
    match inner.getAppFnArgs with
    | (``placeAt, #[pCtx, index, nodes]) =>
        let subHead ← whnfCore substitution
        if subHead.isAppOf ``Point.settled then return none
        let handlers ← foldedHandlers.get
        let mapped ← unfoldToPhrase handlers 64 (mkApp2 substitution (mkConst ``Nodes) nodes)
        match mapped.getAppFnArgs with
        | (``Phrase.var, #[_, _, nodes']) =>
            let nodes'' ← reduceVar nodes'
            let rewritten := mkApp3 (mkConst ``placeAt) tgtCtx index nodes''
            let varExpr := mkApp3 (mkConst ``Phrase.var) tgtCtx (mkConst ``Nodes) nodes''
            let sameTy ← mkEq (mkApp2 substitution (mkConst ``Nodes) nodes) varExpr
            let samePf ← mkExpectedTypeHint (← mkEqRefl varExpr) sameTy
            let eq := mkAppN (mkConst ``placeAt_subst_eq)
              #[pCtx, tgtCtx, index, nodes, substitution, nodes'', samePf]
            return some (rewritten, eq)
        | _ => return none
    | _ => return none

private meta def entryOfHandler : FoldedHandler where
  head := ``entryOf
  normalize _ _ e := pure e
  onValue _ := pure none
  onRename _ _ _ _ _ := pure none
  onSubst _ _ _ _ _ := pure none
  onSubstRename _ tgtCtx _ base contextMap := do
    match base.getAppFnArgs with
    | (``Phrase.subst, #[eSrc, eJudg, callee, eMid, sub]) =>
        let newSub := mkAppN (mkConst ``Substitution.rename) #[eSrc, eMid, tgtCtx, sub, contextMap]
        let rewritten := mkApp5 (mkConst ``Phrase.subst) eSrc eJudg callee tgtCtx newSub
        let eq := mkAppN (mkConst ``Phrase.rename_subst) #[eSrc, eJudg, callee, eMid, tgtCtx, sub, contextMap]
        return some (rewritten, eq)
    | _ => return none
  onSubstComp _ tgtCtx _ base substitution := do
    match base.getAppFnArgs with
    | (``Phrase.subst, #[eSrc, eJudg, callee, eMid, sub1]) =>
        let newSub := mkAppN (mkConst ``Substitution.comp) #[eSrc, eMid, tgtCtx, sub1, substitution]
        let rewritten := mkApp5 (mkConst ``Phrase.subst) eSrc eJudg callee tgtCtx newSub
        let eq := mkAppN (mkConst ``Phrase.subst_comp) #[eSrc, eJudg, callee, eMid, tgtCtx, sub1, substitution]
        return some (rewritten, eq)
    | _ => return none

meta def registerFoldedSettleHandlers : IO Unit := do
  registerFoldedHandler placeAtHandler
  registerFoldedHandler entryOfHandler

meta initialize registerFoldedSettleHandlers

end FoldedSettle

end RePPL.Inference.Marginal.Network

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
