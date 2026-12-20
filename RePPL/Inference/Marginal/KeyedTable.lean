module

public import RePPL.Inference.Marginal.Cell
public import RePPL.Ch.MemScope.Table
public import RePPL.Ch.Meaning.FirstOrder.ProductRead

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.KeyedTable

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal.Cell
open RePPL.Ch.MemScope.Table (overwriteAt overwrite overwrite_same overwrite_other)
open RePPL.Ch.Meaning.FirstOrder.Values (lawMeasure lawMeasure_eq lawMeasure_injective
  lawMeasure_sfinite toAtomic_measurable)

variable {key value : Ty} (keyEvidence : Key key) (valueEvidence : Ch.Syntax.FirstOrder value)

theorem map_congr_fun {α β : Type} {source : Measure.Space α} {target : Measure.Space β}
    (measure : Measure.Measure source) {first second : α → β}
    (firstMeasurable : Measure.MeasurableMap source target first)
    (secondMeasurable : Measure.MeasurableMap source target second) (same : first = second) :
    measure.map first firstMeasurable = measure.map second secondMeasurable := by
  subst same
  rfl

theorem table_redraw
    (law law' : (Space.Monad.laws .prob (space (.arrow key value))).Carrier)
    (laws : (space key).Carrier → (Space.Monad.laws .prob (space value)).Carrier)
    (product : Measure.Pi.IsProduct (lawMeasure .prob (.memo keyEvidence valueEvidence) law)
      fun atom => lawMeasure .prob valueEvidence
        (laws (Space.Comparison.ofAtomic keyEvidence.firstOrder atom)))
    (equality : KeyEquality (space key)) (at_ : (space key).Carrier)
    (fresh : (Space.Monad.laws .prob (space value)).Carrier)
    (product' : Measure.Pi.IsProduct (lawMeasure .prob (.memo keyEvidence valueEvidence) law')
      (Measure.Pi.replace (fun atom => lawMeasure .prob valueEvidence
          (laws (Space.Comparison.ofAtomic keyEvidence.firstOrder atom)))
        (Space.Comparison.toAtomic keyEvidence.firstOrder at_)
        (lawMeasure .prob valueEvidence fresh))) :
    SFinite.map (overwriteAt equality at_)
        (SFinite.product (space (.arrow key value)) (space value)
          (SFinite.ofProbability law, SFinite.ofProbability fresh)) =
      SFinite.ofProbability law' := by
  let memo : Ch.Syntax.FirstOrder (.arrow key value) := .memo keyEvidence valueEvidence
  let keyAt := Space.Comparison.toAtomic keyEvidence.firstOrder at_
  have finite := lawMeasure_sfinite memo law
  have freshFinite := lawMeasure_sfinite valueEvidence fresh
  have freshProbability : (lawMeasure .prob valueEvidence fresh).IsProbability := by
    have coordinate := product'.law_probability keyAt
    rwa [Measure.Pi.replace_same] at coordinate
  have read := RePPL.Ch.Meaning.FirstOrder.ProductRead.product_read
    (toAtomic_measurable memo) (toAtomic_measurable valueEvidence)
    (SFinite.ofProbability law) (SFinite.ofProbability fresh) freshFinite
    (lawMeasure_eq .prob memo law).symm (lawMeasure_eq .prob valueEvidence fresh).symm
  have swapped := Measure.Measure.prod_swap finite freshFinite
  have redrawn := product.redraw keyAt freshProbability finite
  apply lawMeasure_injective .sfin memo
  rw [lawMeasure_eq .sfin, lawMeasure_eq .sfin]
  show ((SFinite.map (overwriteAt equality at_) _).val).map _ _ = _
  rw [SFinite.map_val, Measure.Measure.map_comp]
  refine Eq.trans ?_ ((redrawn.ext product').trans (lawMeasure_eq .prob memo law'))
  rw [← swapped, ← read, Measure.Measure.map_comp]
  refine Eq.trans ?_ (Measure.Measure.map_comp _ _ _ _ _).symm
  apply map_congr_fun
  funext pair
  funext atom
  show Space.Comparison.toAtomic valueEvidence
      (overwriteAt equality at_ pair (Space.Comparison.ofAtomic keyEvidence.firstOrder atom)) = _
  by_cases same : atom = keyAt
  · rw [same, Measure.Pi.replace_same]
    have back : Space.Comparison.ofAtomic keyEvidence.firstOrder keyAt = at_ :=
      Space.Comparison.ofAtomic_toAtomic _ at_
    show Space.Comparison.toAtomic valueEvidence
        (overwrite equality ((pair.1, at_), pair.2)
          (Space.Comparison.ofAtomic keyEvidence.firstOrder keyAt)) = _
    rw [back, overwrite_same]
  · rw [Measure.Pi.replace_other _ _ same]
    have different : Space.Comparison.ofAtomic keyEvidence.firstOrder atom ≠ at_ :=
      fun equal => same (by
        have carried := congrArg (Space.Comparison.toAtomic keyEvidence.firstOrder) equal
        rwa [Space.Comparison.toAtomic_ofAtomic] at carried)
    show Space.Comparison.toAtomic valueEvidence
        (overwrite equality ((pair.1, at_), pair.2)
          (Space.Comparison.ofAtomic keyEvidence.firstOrder atom)) = _
    rw [overwrite_other _ _ _ different]
    rfl

variable {T : QuasiBorel.Space.{0, 0} SFinite.realSource}

noncomputable def cellProb (draw : Hom T (Space.Monad.laws .prob (space value))) :
    Hom (Space.sum T (space value)) (Space.Monad.laws .prob (space value)) :=
  Space.copair draw (Space.Monad.Laws.unit .prob (space value))

noncomputable def drawLaw (draw : Hom T (Space.Monad.laws .prob (space value))) :
    Hom T (SFinite.object (space value)) :=
  Hom.comp (SFinite.ofProbabilityHom (space value)) draw

theorem cellProb_embed (draw : Hom T (Space.Monad.laws .prob (space value)))
    (c : (Space.sum T (space value)).Carrier) :
    SFinite.ofProbability (cellProb draw c) = cell (drawLaw draw) c := by
  cases c with
  | inl statistic => rfl
  | inr latent => exact SFinite.ofProbability_pure latent

noncomputable def realize {Δ : Ctx} (draw : Hom T (Space.Monad.laws .prob (space value)))
    (get : Hom (environment (key :: Δ)) (Space.sum T (space value))) :
    Hom (environment Δ) (Space.Monad.laws .prob (space (.arrow key value))) :=
  Space.Countable.memValue keyEvidence valueEvidence (Hom.comp (cellProb draw) get)

noncomputable def beside {Y : QuasiBorel.Space.{0, 0} SFinite.realSource}
    (draw : Hom T (Space.Monad.laws .prob (space value))) :
    Hom (Space.product Y (Space.sum T (space value))) (SFinite.object (Space.product Y (space value))) :=
  SFinite.bindContext (Hom.comp (cell (drawLaw draw)) (Space.second _ _))
    (Hom.comp (SFinite.unit _)
      (Space.pair (Hom.comp (Space.first _ _) (Space.first _ _)) (Space.second _ _)))

noncomputable def tableKernel {Y : QuasiBorel.Space.{0, 0} SFinite.realSource}
    (equality : KeyEquality (space key)) (at_ : (space key).Carrier)
    (source : Hom (space value) (SFinite.object (Space.product Y (space value)))) :
    Hom (Space.product (space value) (space (.arrow key value)))
      (SFinite.object (Space.product Y (space (.arrow key value)))) :=
  SFinite.bindContext (Hom.comp source (Space.first _ _))
    (Hom.comp (SFinite.unit _)
      (Space.pair (Hom.comp (Space.first _ _) (Space.second _ _))
        (Hom.comp (overwriteAt equality at_)
          (Space.pair (Hom.comp (Space.second _ _) (Space.first _ _))
            (Hom.comp (Space.second _ _) (Space.second _ _))))))

noncomputable def tableSource {Y : QuasiBorel.Space.{0, 0} SFinite.realSource}
    (equality : KeyEquality (space key)) (at_ : (space key).Carrier)
    (source : Hom (space value) (SFinite.object (Space.product Y (space value)))) :
    Hom (space (.arrow key value)) (SFinite.object (Space.product Y (space (.arrow key value)))) :=
  Hom.comp (tableKernel equality at_ source)
    (Space.pair
      (Hom.comp (Space.evaluate _ _)
        (Space.pair (Hom.identity _) (Hom.constant _ (space key) at_)))
      (Hom.identity _))

noncomputable def tableExit {Δ : Ctx} {Y : QuasiBorel.Space.{0, 0} SFinite.realSource}
    (draw : Hom T (Space.Monad.laws .prob (space value)))
    (get : Hom (environment (key :: Δ)) (Space.sum T (space value)))
    (next : Hom (Space.sum T (space value)) (environment Δ)) :
    Hom (Space.product Y (Space.sum T (space value)))
      (SFinite.object (Space.product Y (space (.arrow key value)))) :=
  SFinite.bindContext
    (Hom.comp (SFinite.ofProbabilityHom _)
      (Hom.comp (realize keyEvidence valueEvidence draw get) (Hom.comp next (Space.second _ _))))
    (Hom.comp (SFinite.unit _)
      (Space.pair (Hom.comp (Space.first _ _) (Space.first _ _)) (Space.second _ _)))

noncomputable def writeBeside {Y : QuasiBorel.Space.{0, 0} SFinite.realSource}
    (draw : Hom T (Space.Monad.laws .prob (space value)))
    (equality : KeyEquality (space key)) (at_ : (space key).Carrier) :
    Hom (Space.product (space (.arrow key value)) (Space.product Y (Space.sum T (space value))))
      (SFinite.object (Space.product Y (space (.arrow key value)))) :=
  SFinite.bindContext (Hom.comp (cell (drawLaw draw)) (Hom.comp (Space.second _ _) (Space.second _ _)))
    (Hom.comp (SFinite.unit _)
      (Space.pair (Hom.comp (Space.first _ _) (Hom.comp (Space.second _ _) (Space.first _ _)))
        (Hom.comp (overwriteAt equality at_)
          (Space.pair (Hom.comp (Space.first _ _) (Space.first _ _)) (Space.second _ _)))))

theorem overwrite_twice (equality : KeyEquality (space key)) (at_ : (space key).Carrier)
    (table : (space (.arrow key value)).Carrier) (first second : (space value).Carrier) :
    overwriteAt equality at_ (overwriteAt equality at_ (table, first), second) =
      overwriteAt equality at_ (table, second) := by
  apply Hom.ext
  intro k
  show overwrite equality ((overwrite equality ((table, at_), first), at_), second) k =
    overwrite equality ((table, at_), second) k
  by_cases same : k = at_
  · subst same
    rw [overwrite_same, overwrite_same]
  · rw [overwrite_other _ _ _ same, overwrite_other _ _ _ same, overwrite_other _ _ _ same]

theorem keyed_lift {Δ : Ctx} {Y : QuasiBorel.Space.{0, 0} SFinite.realSource}
    (draw : Hom T (Space.Monad.laws .prob (space value)))
    (get : Hom (environment (key :: Δ)) (Space.sum T (space value)))
    (equality : KeyEquality (space key)) (at_ : (space key).Carrier)
    (point : (environment Δ).Carrier)
    (next : Hom (Space.sum T (space value)) (environment Δ))
    (same_ : ∀ c, get (at_, next c) = c)
    (other : ∀ k c, k ≠ at_ → get (k, next c) = get (k, point))
    (source : Hom (space value) (SFinite.object (Space.product Y (space value))))
    (target : Hom (Space.sum T (space value))
      (SFinite.object (Space.product Y (Space.sum T (space value)))))
    (square : Commutes (cell (drawLaw draw)) source target (beside draw) (get (at_, point))) :
    SFinite.bind (SFinite.ofProbability (realize keyEvidence valueEvidence draw get point))
        (tableSource equality at_ source) =
      SFinite.bind (target (get (at_, point))) (tableExit keyEvidence valueEvidence draw get next) := by
  unfold Commutes at square
  have product := RePPL.Ch.MemScope.Table.memValue_product keyEvidence valueEvidence
    (Hom.comp (cellProb draw) get) point
  have read := RePPL.Ch.MemScope.Table.read_law keyEvidence valueEvidence
    (realize keyEvidence valueEvidence draw get point) (fun k => cellProb draw (get (k, point)))
    product equality at_ (tableKernel equality at_ source)
  refine read.trans ?_
  let post : (space (.arrow key value)).Carrier →
      Hom (Space.product Y (space value)) (SFinite.object (Space.product Y (space (.arrow key value)))) :=
    fun table => Hom.comp (SFinite.unit _)
      (Space.pair (Space.first _ _)
        (Hom.comp (overwriteAt equality at_)
          (Space.pair (Hom.constant _ (space (.arrow key value)) table) (Space.second _ _))))
  have inner : ∀ table,
      SFinite.bindContext
          (Hom.constant _ _ (SFinite.ofProbability (cellProb draw (get (at_, point)))))
          (Hom.comp (tableKernel equality at_ source)
            (Space.pair (Space.second _ _) (overwriteAt equality at_))) table =
        SFinite.bindContext (Hom.constant _ _ (target (get (at_, point))))
          (writeBeside draw equality at_) table := by
    intro table
    rw [SFinite.bindContext_apply, SFinite.bindContext_apply]
    show SFinite.bind (SFinite.ofProbability (cellProb draw (get (at_, point)))) _ =
      SFinite.bind (target (get (at_, point))) _
    rw [cellProb_embed]
    have viaSource : SFinite.bind (cell (drawLaw draw) (get (at_, point)))
        (Space.curry (Hom.comp (tableKernel equality at_ source)
          (Space.pair (Space.second _ _) (overwriteAt equality at_))) table) =
        SFinite.bind (SFinite.bind (cell (drawLaw draw) (get (at_, point))) source) (post table) := by
      rw [SFinite.bind_assoc]
      refine SFinite.bind_congr rfl fun latent => ?_
      show tableKernel equality at_ source (latent, overwriteAt equality at_ (table, latent)) =
        SFinite.bind (source latent) (post table)
      rw [tableKernel, SFinite.bindContext_apply]
      refine SFinite.bind_congr rfl fun pair => ?_
      show SFinite.pure (Space.product Y (space (.arrow key value))) (pair.1,
          overwriteAt equality at_ (overwriteAt equality at_ (table, latent), pair.2)) =
        SFinite.pure (Space.product Y (space (.arrow key value)))
          (pair.1, overwriteAt equality at_ (table, pair.2))
      rw [overwrite_twice]
    rw [viaSource, square, SFinite.bind_assoc]
    refine SFinite.bind_congr rfl fun beside' => ?_
    show SFinite.bind (beside draw beside') (post table) = writeBeside draw equality at_ (table, beside')
    rw [beside, writeBeside, SFinite.bindContext_apply, SFinite.bindContext_apply, SFinite.bind_assoc]
    refine SFinite.bind_congr rfl fun latent => ?_
    show SFinite.bind (SFinite.pure _ (beside'.1, latent)) (post table) = _
    rw [SFinite.pure_bind]
    rfl
  rw [SFinite.bind_congr rfl inner, SFinite.bind_comm]
  refine SFinite.bind_congr rfl fun beside' => ?_
  obtain ⟨output, c⟩ := beside'
  rw [SFinite.bindContext_apply]
  have nextProduct := RePPL.Ch.MemScope.Table.memValue_product keyEvidence valueEvidence
    (Hom.comp (cellProb draw) get) (next c)
  have product' := nextProduct.congr_laws (other := Measure.Pi.replace
      (fun atom => lawMeasure .prob valueEvidence
        (cellProb draw (get (Space.Comparison.ofAtomic keyEvidence.firstOrder atom, point))))
      (Space.Comparison.toAtomic keyEvidence.firstOrder at_)
      (lawMeasure .prob valueEvidence (cellProb draw c))) fun atom => by
    by_cases same : atom = Space.Comparison.toAtomic keyEvidence.firstOrder at_
    · rw [same, Measure.Pi.replace_same]
      show lawMeasure .prob valueEvidence (cellProb draw (get
        (Space.Comparison.ofAtomic keyEvidence.firstOrder
          (Space.Comparison.toAtomic keyEvidence.firstOrder at_), next c))) = _
      rw [Space.Comparison.ofAtomic_toAtomic, same_]
    · rw [Measure.Pi.replace_other _ _ same]
      have different : Space.Comparison.ofAtomic keyEvidence.firstOrder atom ≠ at_ :=
        fun equal => same (by
          have carried := congrArg (Space.Comparison.toAtomic keyEvidence.firstOrder) equal
          rwa [Space.Comparison.toAtomic_ofAtomic] at carried)
      show lawMeasure .prob valueEvidence (cellProb draw (get
        (Space.Comparison.ofAtomic keyEvidence.firstOrder atom, next c))) = _
      rw [other _ c different]
  have redrawn := table_redraw keyEvidence valueEvidence
    (realize keyEvidence valueEvidence draw get point) (realize keyEvidence valueEvidence draw get (next c))
    (fun k => cellProb draw (get (k, point))) product equality at_ (cellProb draw c) product'
  let beside'' : Hom (space (.arrow key value))
      (SFinite.object (Space.product Y (space (.arrow key value)))) :=
    Hom.comp (SFinite.unit _) (Space.pair (Hom.constant _ Y output) (Hom.identity _))
  let written : Hom (Space.product (space (.arrow key value)) (space value))
      (SFinite.object (Space.product Y (space (.arrow key value)))) :=
    Hom.comp beside'' (overwriteAt equality at_)
  calc _ = SFinite.bind (SFinite.ofProbability (realize keyEvidence valueEvidence draw get point))
          (SFinite.bindContext (Hom.constant _ _ (SFinite.ofProbability (cellProb draw c)))
            written) := by
        refine SFinite.bind_congr rfl fun table => ?_
        show writeBeside draw equality at_ (table, (output, c)) = _
        rw [writeBeside, SFinite.bindContext_apply, SFinite.bindContext_apply, cellProb_embed]
        rfl
    _ = SFinite.bind (SFinite.product _ _
          (SFinite.ofProbability (realize keyEvidence valueEvidence draw get point),
            SFinite.ofProbability (cellProb draw c))) written := (SFinite.product_bind _ _ _).symm
    _ = SFinite.bind (SFinite.map (overwriteAt equality at_) (SFinite.product _ _
          (SFinite.ofProbability (realize keyEvidence valueEvidence draw get point),
            SFinite.ofProbability (cellProb draw c)))) beside'' := (SFinite.bind_map _ (overwriteAt equality at_) beside'').symm
    _ = SFinite.bind (SFinite.ofProbability (realize keyEvidence valueEvidence draw get (next c)))
          beside'' := by rw [redrawn]
    _ = _ := by
        rw [tableExit, SFinite.bindContext_apply]
        rfl

noncomputable def tagged {Y Z : QuasiBorel.Space.{0, 0} SFinite.realSource} (output : Y.Carrier) :
    Hom (SFinite.object Z) (SFinite.object (Space.product Y Z)) :=
  SFinite.map (Space.pair (Hom.constant _ Y output) (Hom.identity Z))

theorem commutes_beside {Y : QuasiBorel.Space.{0, 0} SFinite.realSource}
    (draw : Hom T (Space.Monad.laws .prob (space value))) (output : Y.Carrier)
    {source : Hom (space value) (SFinite.object (space value))}
    {target : Hom (Space.sum T (space value)) (SFinite.object (Space.sum T (space value)))}
    (c : (Space.sum T (space value)).Carrier)
    (square : Commutes (cell (drawLaw draw)) source target (cell (drawLaw draw)) c) :
    Commutes (cell (drawLaw draw)) (Hom.comp (tagged output) source)
      (Hom.comp (tagged output) target) (beside draw) c := by
  unfold Commutes at square ⊢
  show SFinite.bind _ (Hom.comp (SFinite.map _) source) = SFinite.bind (SFinite.map _ (target c)) _
  rw [← SFinite.map_bind, square, SFinite.map_bind, SFinite.bind_map]
  refine SFinite.bind_congr rfl fun c' => ?_
  show SFinite.map _ (cell (drawLaw draw) c') = beside draw (output, c')
  rw [beside, SFinite.bindContext_apply]
  refine (congrArg (SFinite.map _) (SFinite.bind_unit (cell (drawLaw draw) c')).symm).trans ?_
  rw [SFinite.map_bind]
  refine SFinite.bind_congr rfl fun latent => ?_
  show SFinite.map _ (SFinite.pure _ latent) = SFinite.pure _ _
  rw [SFinite.map_pure]
  rfl

theorem keyed_update {Δ : Ctx} {Y : QuasiBorel.Space.{0, 0} SFinite.realSource}
    (draw : Hom T (Space.Monad.laws .prob (space value)))
    (get : Hom (environment (key :: Δ)) (Space.sum T (space value)))
    (equality : KeyEquality (space key)) (at_ : (space key).Carrier)
    (point : (environment Δ).Carrier)
    (next : Hom (Space.sum T (space value)) (environment Δ))
    (same_ : ∀ c, get (at_, next c) = c)
    (other : ∀ k c, k ≠ at_ → get (k, next c) = get (k, point))
    (likelihood : Hom (space value) SFinite.weightSpace) (evidence : Hom T SFinite.weightSpace)
    (move : Hom T T)
    (scores : ∀ statistic, SFinite.weight likelihood (drawLaw draw statistic) =
      SFinite.scale (space value) (evidence statistic, drawLaw draw (move statistic)))
    (output : Y.Carrier) :
    SFinite.bind (SFinite.ofProbability (realize keyEvidence valueEvidence draw get point))
        (tableSource equality at_ (Hom.comp (tagged output) (scoreSource likelihood))) =
      SFinite.bind (tagged output (updateTarget likelihood evidence move (get (at_, point))))
        (tableExit keyEvidence valueEvidence draw get next) :=
  keyed_lift keyEvidence valueEvidence draw get equality at_ point next same_ other _
    (Hom.comp (tagged output) (updateTarget likelihood evidence move))
    (commutes_beside draw output _
      (update_commutes (drawLaw draw) likelihood evidence move scores _))

theorem keyed_force {Δ : Ctx}
    (draw : Hom T (Space.Monad.laws .prob (space value)))
    (get : Hom (environment (key :: Δ)) (Space.sum T (space value)))
    (equality : KeyEquality (space key)) (at_ : (space key).Carrier)
    (point : (environment Δ).Carrier)
    (next : Hom (Space.sum T (space value)) (environment Δ))
    (same_ : ∀ c, get (at_, next c) = c)
    (other : ∀ k c, k ≠ at_ → get (k, next c) = get (k, point)) :
    SFinite.bind (SFinite.ofProbability (realize keyEvidence valueEvidence draw get point))
        (tableSource equality at_ copySource) =
      SFinite.bind (forceTarget (drawLaw draw) (get (at_, point)))
        (tableExit keyEvidence valueEvidence draw get next) :=
  keyed_lift keyEvidence valueEvidence draw get equality at_ point next same_ other _
    (forceTarget (drawLaw draw)) (force_commutes (drawLaw draw) _)

end RePPL.Inference.Marginal.KeyedTable
