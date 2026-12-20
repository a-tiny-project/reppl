module

public import RePPL.Inference.Marginal.KeyedTable
public import RePPL.Inference.Marginal.Drawn
public import RePPL.Inference.Marginal.Place

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.TableLatent

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Inference.Marginal.Cell RePPL.Inference.Marginal.KeyedTable
open RePPL.Ch.MemScope.Table (overwriteAt overwrite overwrite_same overwrite_other)

variable {key value : Ty} (keyEvidence : Key key) (valueEvidence : Ch.Syntax.FirstOrder value)
  {T : QuasiBorel.Space.{0, 0} SFinite.realSource}

noncomputable def evalAt (at_ : (space key).Carrier) : Hom (space (.arrow key value)) (space value) :=
  Hom.comp (Space.evaluate _ _) (Space.pair (Hom.identity _) (Hom.constant _ (space key) at_))

section Defer

variable {Γ Δ : Ctx} {stat : Ty} {L : QuasiBorel.Space.{0, 0} SFinite.realSource}

theorem mem_law {Δ₀ : Ctx} {body : Code (key :: Γ) .prob value} (bodySafe : Safe body Measure.Set.univ)
    (draw : Hom T (Space.Monad.laws .prob (space value)))
    (get : Hom (environment (key :: Δ₀)) (Space.sum T (space value)))
    (input : (environment Γ).Carrier) (parameter : (environment Δ₀).Carrier)
    (draws : ∀ k, Safe.Meaning.meaning body bodySafe (k, input) = cellProb draw (get (k, parameter))) :
    law (Code.mem keyEvidence body) (Safe.mem_firstOrder keyEvidence bodySafe valueEvidence) input =
      Space.Monad.Laws.embed .prob (space (.arrow key value))
        (realize keyEvidence valueEvidence draw get parameter) := by
  refine congrArg (Space.Monad.Laws.embed .prob (space (.arrow key value))) ?_
  rw [Safe.Values.mem_firstOrder keyEvidence body bodySafe valueEvidence]
  exact Space.Countable.memValue_congr_at keyEvidence valueEvidence (Safe.Meaning.meaning body bodySafe)
    (Hom.comp (cellProb draw) get) (leftInput := input) (rightInput := parameter) draws

end Defer

section Keyed

variable {Δ : Ctx} (draw : Hom T (Space.Monad.laws .prob (space value)))
  (get : Hom (environment (key :: Δ)) (Space.sum T (space value)))
  (equality : KeyEquality (space key)) (at_ : (space key).Carrier)
  (point : (environment Δ).Carrier) (next : Hom (Space.sum T (space value)) (environment Δ))

theorem overwrite_self (table : (space (.arrow key value)).Carrier) :
    overwriteAt equality at_ (table, table at_) = table := by
  apply Hom.ext
  intro k
  show overwrite equality ((table, at_), table at_) k = table k
  by_cases same : k = at_
  · subst same
    rw [overwrite_same]
  · rw [overwrite_other _ _ _ same]

theorem first_at {X Y : QuasiBorel.Space.{0, 0} SFinite.realSource} (point : (Space.product X Y).Carrier) :
    Space.first X Y point = point.1 := rfl

theorem second_at {X Y : QuasiBorel.Space.{0, 0} SFinite.realSource} (point : (Space.product X Y).Carrier) :
    Space.second X Y point = point.2 := rfl

theorem map_scale_pure {Y Z : QuasiBorel.Space.{0, 0} SFinite.realSource} (function : Hom Y Z)
    (weight : Probability.Real.ENNReal) (point : Y.Carrier) :
    SFinite.map function (SFinite.scale Y (weight, SFinite.pure Y point)) =
      SFinite.scale Z (weight, SFinite.pure Z (function point)) := by
  have viaBind : SFinite.map function (SFinite.scale Y (weight, SFinite.pure Y point)) =
      SFinite.bind (SFinite.scale Y (weight, SFinite.pure Y point)) (Hom.comp (SFinite.unit Z) function) :=
    rfl
  rw [viaBind, ← SFinite.scale_bind, SFinite.pure_bind]
  rfl

theorem tagged_scale_pure {Y Z : QuasiBorel.Space.{0, 0} SFinite.realSource} (output : Y.Carrier)
    (weight : Probability.Real.ENNReal) (point : Z.Carrier) :
    tagged output (SFinite.scale Z (weight, SFinite.pure Z point)) =
      SFinite.scale (Space.product Y Z) (weight, SFinite.pure (Space.product Y Z) (output, point)) :=
  map_scale_pure _ _ _

theorem tableSource_at {Y : QuasiBorel.Space.{0, 0} SFinite.realSource}
    (source : Hom (space value) (SFinite.object (Space.product Y (space value))))
    (table : (space (.arrow key value)).Carrier) :
    tableSource equality at_ source table = tableKernel equality at_ source (table at_, table) := rfl

theorem tableKernel_at {Y : QuasiBorel.Space.{0, 0} SFinite.realSource}
    (source : Hom (space value) (SFinite.object (Space.product Y (space value))))
    (latent : (space value).Carrier) (table : (space (.arrow key value)).Carrier) :
    tableKernel equality at_ source (latent, table) =
      SFinite.bind (source latent)
        (Hom.comp (SFinite.unit _) (Space.pair (Space.first Y (space value))
          (Hom.comp (overwriteAt equality at_)
            (Space.pair (Hom.constant _ (space (.arrow key value)) table) (Space.second Y (space value)))))) := by
  rw [tableKernel, SFinite.bindContext_apply]
  exact SFinite.bind_congr rfl fun _ => rfl

theorem tableSource_copy (table : (space (.arrow key value)).Carrier) :
    tableSource equality at_ (copySource (X := space value)) table =
      SFinite.pure (Space.product (space value) (space (.arrow key value))) (table at_, table) := by
  rw [tableSource_at, tableKernel_at]
  simp only [copySource, comp_at, unit_at, pair_at, identity_at, SFinite.pure_bind, constant_at,
    first_at, second_at]
  erw [overwrite_self]

theorem tableSource_keeps {Y : QuasiBorel.Space.{0, 0} SFinite.realSource}
    (source : Hom (space value) (SFinite.object (Space.product Y (space value))))
    (weight : Hom (space value) SFinite.weightSpace) (output : Hom (space value) Y)
    (keeps : ∀ latent, source latent =
      SFinite.scale _ (weight latent, SFinite.pure _ (output latent, latent)))
    (table : (space (.arrow key value)).Carrier) :
    tableSource equality at_ source table =
      SFinite.scale (Space.product Y (space (.arrow key value)))
        (weight (table at_), SFinite.pure _ (output (table at_), table)) := by
  rw [tableSource_at, tableKernel_at, keeps, ← SFinite.scale_bind, SFinite.pure_bind]
  simp only [comp_at, unit_at, pair_at, constant_at, first_at, second_at]
  erw [overwrite_self]

theorem tableExit_forget {Y : QuasiBorel.Space.{0, 0} SFinite.realSource} (output : Y.Carrier)
    (c : (Space.sum T (space value)).Carrier) :
    SFinite.map (Space.second Y (space (.arrow key value)))
        (tableExit keyEvidence valueEvidence draw get next (output, c)) =
      SFinite.ofProbability (realize keyEvidence valueEvidence draw get (next c)) := by
  rw [tableExit, SFinite.bindContext_apply, SFinite.map_bind]
  refine (SFinite.bind_congr rfl fun table => ?_).trans (SFinite.bind_unit _)
  simp only [comp_at, Space.curry_apply, unit_at, pair_at, first_at, second_at, SFinite.map_pure]

theorem tableExit_at {Y : QuasiBorel.Space.{0, 0} SFinite.realSource} (output : Y.Carrier)
    (c : (Space.sum T (space value)).Carrier) :
    tableExit keyEvidence valueEvidence draw get next (output, c) =
      SFinite.map (Space.pair (Hom.constant _ Y output) (Hom.identity _))
        (SFinite.ofProbability (realize keyEvidence valueEvidence draw get (next c))) := by
  have viaBind : SFinite.map (Space.pair (Hom.constant _ Y output) (Hom.identity (space (.arrow key value))))
        (SFinite.ofProbability (realize keyEvidence valueEvidence draw get (next c))) =
      SFinite.bind (SFinite.ofProbability (realize keyEvidence valueEvidence draw get (next c)))
        (Hom.comp (SFinite.unit _) (Space.pair (Hom.constant _ Y output) (Hom.identity _))) := rfl
  rw [viaBind, tableExit, SFinite.bindContext_apply]
  exact SFinite.bind_congr rfl fun _ => rfl

include equality in

theorem table_force_joint (same_ : ∀ c, get (at_, next c) = c)
    (other : ∀ k c, k ≠ at_ → get (k, next c) = get (k, point)) :
    SFinite.map (Space.pair (evalAt at_) (Hom.identity _))
        (SFinite.ofProbability (realize keyEvidence valueEvidence draw get point)) =
      SFinite.bind (cell (drawLaw draw) (get (at_, point)))
        (Hom.comp (tableExit keyEvidence valueEvidence draw get next)
          (Space.pair (Hom.identity _) (Space.inr T (space value)))) := by
  have viaBind : SFinite.map (Space.pair (evalAt at_) (Hom.identity (space (.arrow key value))))
        (SFinite.ofProbability (realize keyEvidence valueEvidence draw get point)) =
      SFinite.bind (SFinite.ofProbability (realize keyEvidence valueEvidence draw get point))
        (Hom.comp (SFinite.unit _) (Space.pair (evalAt at_) (Hom.identity _))) := rfl
  rw [viaBind]
  refine Eq.trans ?_ ((keyed_force keyEvidence valueEvidence draw get equality at_ point next same_
    other).trans ?_)
  · refine SFinite.bind_congr rfl fun table => ?_
    rw [tableSource_copy]
    rfl
  · rw [forceTarget_apply, SFinite.bind_assoc]
    refine SFinite.bind_congr rfl fun latent => ?_
    simp only [comp_at, extend_at, unit_at, pair_at, identity_at, SFinite.pure_bind]

include equality in

theorem table_held (same_ : ∀ c, get (at_, next c) = c)
    (other : ∀ k c, k ≠ at_ → get (k, next c) = get (k, point)) (v : (space value).Carrier)
    (held : get (at_, point) = Space.inr T (space value) v) :
    SFinite.Concentrated (SFinite.ofProbability (realize keyEvidence valueEvidence draw get point))
      fun table => table at_ = v := by
  have stays : realize keyEvidence valueEvidence draw get (next (Space.inr T (space value) v)) =
      realize keyEvidence valueEvidence draw get point :=
    Space.Countable.memValue_congr_at keyEvidence valueEvidence (Hom.comp (cellProb draw) get)
      (Hom.comp (cellProb draw) get) fun k => by
        by_cases here : k = at_
        · subst here
          rw [comp_at, comp_at, same_, held]
        · rw [comp_at, comp_at, other k _ here]
  intro Y left right agree
  let back : Hom (Space.product (space value) (space (.arrow key value))) (space (.arrow key value)) :=
    Hom.comp (overwriteAt equality at_) (Space.pair (Space.second _ _) (Space.first _ _))
  have restore : ∀ kernel : Hom (space (.arrow key value)) (SFinite.object Y),
      kernel = Hom.comp (Hom.comp kernel back) (Space.pair (evalAt at_) (Hom.identity _)) := by
    intro kernel
    apply Hom.ext
    intro table
    show kernel table = kernel (overwriteAt equality at_ (table, table at_))
    rw [overwrite_self]
  have joint : SFinite.map (Space.pair (evalAt at_) (Hom.identity _))
        (SFinite.ofProbability (realize keyEvidence valueEvidence draw get point)) =
      SFinite.map (Space.pair (Hom.constant _ (space value) v) (Hom.identity _))
        (SFinite.ofProbability (realize keyEvidence valueEvidence draw get point)) := by
    rw [table_force_joint keyEvidence valueEvidence draw get equality at_ point next same_ other, held,
      cell_inr, SFinite.pure_bind, comp_at, pair_at, identity_at, tableExit_at, stays]
  have reroute : ∀ kernel : Hom (space (.arrow key value)) (SFinite.object Y),
      SFinite.bind (SFinite.ofProbability (realize keyEvidence valueEvidence draw get point)) kernel =
        SFinite.bind (SFinite.ofProbability (realize keyEvidence valueEvidence draw get point))
          (Hom.comp (Hom.comp kernel back) (Space.pair (Hom.constant _ (space value) v) (Hom.identity _))) := by
    intro kernel
    refine (congrArg (SFinite.bind _) (restore kernel)).trans ?_
    rw [← SFinite.bind_map, joint, SFinite.bind_map]
  rw [reroute left, reroute right]
  refine SFinite.bind_congr rfl fun table => agree _ ?_
  show overwrite equality ((table, at_), v) at_ = v
  exact overwrite_same equality table at_ v

include equality in

theorem table_score (same_ : ∀ c, get (at_, next c) = c)
    (other : ∀ k c, k ≠ at_ → get (k, next c) = get (k, point))
    (likelihood : Hom (space value) (space (.real .nonneg))) (evidence : Hom T SFinite.weightSpace)
    (move : Hom T T)
    (scores : ∀ statistic,
      SFinite.bind (drawLaw draw statistic) (weighted likelihood) =
        SFinite.scale _ (evidence statistic, drawLaw draw (move statistic))) :
    SFinite.bind (SFinite.ofProbability (realize keyEvidence valueEvidence draw get point))
        (weighted (Hom.comp likelihood (evalAt at_))) =
      SFinite.bind (updateTarget (Hom.comp finiteWeight likelihood) evidence move (get (at_, point)))
        (Hom.comp (Hom.comp (SFinite.ofProbabilityHom _) (realize keyEvidence valueEvidence draw get))
          next) := by
  have lifted := keyed_update keyEvidence valueEvidence draw get equality at_ point next same_ other
    (Hom.comp finiteWeight likelihood) evidence move
    scores (Y := Space.terminal SFinite.realSource) ()
  have projected := congrArg
    (SFinite.map (Space.second (Space.terminal SFinite.realSource) (space (.arrow key value)))) lifted
  have untagged : tagged () (updateTarget (Hom.comp finiteWeight likelihood) evidence move (get (at_, point))) =
      SFinite.map (Space.pair (Hom.constant _ (Space.terminal SFinite.realSource) ()) (Hom.identity _))
        (updateTarget (Hom.comp finiteWeight likelihood) evidence move (get (at_, point))) := rfl
  rw [SFinite.map_bind, SFinite.map_bind, untagged, SFinite.bind_map] at projected
  refine Eq.trans ?_ (projected.trans ?_)
  · refine SFinite.bind_congr rfl fun table => ?_
    rw [comp_at (SFinite.map _), tableSource_keeps equality at_ _ (Hom.comp finiteWeight likelihood)
      (Hom.constant _ (Space.terminal SFinite.realSource) ()) (fun latent => by
        rw [comp_at, scoreSource, comp_at, pair_at, identity_at, weightedPoint_scale, tagged_scale_pure]
        rfl), map_scale_pure, second_at]
    rfl
  · refine SFinite.bind_congr rfl fun c => ?_
    simp only [comp_at]
    erw [tableExit_forget keyEvidence valueEvidence draw get next (Y := Space.terminal SFinite.realSource) () c]
    rfl

include equality in

theorem table_absorb (same_ : ∀ c, get (at_, next c) = c)
    (other : ∀ k c, k ≠ at_ → get (k, next c) = get (k, point))
    (likelihood : Hom (space value) (space (.real .nonneg)))
    (evidence : Hom T (space (.real .nonneg))) (move : Hom T T)
    (scores : ∀ statistic,
      SFinite.bind (drawLaw draw statistic) (weighted likelihood) =
        SFinite.scale _ (finiteWeight (evidence statistic), drawLaw draw (move statistic))) :
    SFinite.bind (SFinite.ofProbability (realize keyEvidence valueEvidence draw get point))
        (weighted (Hom.comp likelihood (evalAt at_))) =
      SFinite.scale _
        (Space.copair (Hom.comp finiteWeight evidence) (Hom.comp finiteWeight likelihood) (get (at_, point)),
          SFinite.ofProbability (realize keyEvidence valueEvidence draw get
            (next (Space.copair (Hom.comp (Space.inl T (space value)) move) (Space.inr T (space value))
              (get (at_, point)))))) := by
  have updated : updateTarget (Hom.comp finiteWeight likelihood) (Hom.comp finiteWeight evidence) move
        (get (at_, point)) =
      SFinite.scale (Space.sum T (space value))
        (Space.copair (Hom.comp finiteWeight evidence) (Hom.comp finiteWeight likelihood) (get (at_, point)),
          SFinite.pure _ (Space.copair (Hom.comp (Space.inl T (space value)) move)
            (Space.inr T (space value)) (get (at_, point)))) := rfl
  rw [table_score keyEvidence valueEvidence draw get equality at_ point next same_ other likelihood
      (Hom.comp finiteWeight evidence) move scores,
    updated, ← SFinite.scale_bind, SFinite.pure_bind]
  rfl

end Keyed

end RePPL.Inference.Marginal.TableLatent
