module

public import RePPL.Ch.Meaning.Memo.Recursive.Residual
public import RePPL.Ch.Meaning.Memo.Recursive.Step

@[expose] public section

set_option autoImplicit false

/-!
# A ranked fetch reads a recursive table

A fetch of a recursive table is a `Code.rankFix` over `(key, Store)`, ranked by
`fetchRank rank`, whose step holds a key's value once drawn and otherwise runs
the swapped translation of the body (`fetchStep`). Each call simulates reading
the table at its key, given the store: the table's law there is the residual of
the store's clamp, and the call grows the store only at keys ranked at most its
own (`atMostWorld`, `fetches_rankFix`).
-/

namespace RePPL.Ch.Meaning.Memo.Recursive

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Syntax.Binding Translate FirstOrder.MemoCache

attribute [local instance] Classical.propDecidable

variable {base : Ctx} {key result rankTy : Ty} (keyed : Key key)
  (output : Syntax.FirstOrder result)
  (order : RankType rankTy) (rank : Val [key] rankTy)

/-! ### Worlds -/

/-- Stores that grow only at keys ranked at most a bound. -/
def atMostWorld (bound : (Space.Types.space key).Carrier) :
    Simulate.World (Sound.StoreSpace (Store key result)) where
  le earlier later := Keyed.cacheExtends (entries earlier) (entries later) ∧
    ∀ point, (order.order Carrier.Base.base).lt (rankOf rank (keyPoint keyed bound))
        (rankOf rank (keyPoint keyed point)) →
      Keyed.cacheRead (entries later) point = Keyed.cacheRead (entries earlier) point
  refl _ := ⟨Keyed.cacheExtends_refl _, fun _ _ => rfl⟩
  trans first second := ⟨Keyed.cacheExtends_trans first.1 second.1, fun point above =>
    (second.2 point above).trans (first.2 point above)⟩

theorem belowWorld_of_atMost {lower upper : (Space.Types.space key).Carrier}
    (less : (order.order Carrier.Base.base).lt (rankOf rank (keyPoint keyed lower))
      (rankOf rank (keyPoint keyed upper)))
    {earlier later : (Space.Types.space (Store key result)).Carrier}
    (grown : (atMostWorld keyed order rank lower).le earlier later) :
    (belowWorld keyed order rank upper).le earlier later := by
  refine ⟨grown.1, fun point notBelow => grown.2 point ?_⟩
  rcases (order.order Carrier.Base.base).total (rankOf rank (keyPoint keyed point))
      (rankOf rank (keyPoint keyed upper)) with below | same | above
  · exact absurd below notBelow
  · rw [same]
    exact less
  · exact (order.order Carrier.Base.base).trans less above

theorem entries_encode (values : List ((Space.Types.space key).Carrier × (Space.Types.space result).Carrier)) :
    entries (FirstOrder.List.encode (element := .product key result) values) = values :=
  FirstOrder.List.decode_encode (element := .product key result) values

/-- The store with a value appended at a key. -/
noncomputable def appendStore (store : (Space.Types.space (Store key result)).Carrier)
    (point : (Space.Types.space key).Carrier) (value : (Space.Types.space result).Carrier) :
    (Space.Types.space (Store key result)).Carrier :=
  FirstOrder.List.encode (element := .product key result) (List.append (entries store) [(point, value)])

theorem atMost_append {bound : (Space.Types.space key).Carrier}
    {earlier later : (Space.Types.space (Store key result)).Carrier}
    (grown : (belowWorld keyed order rank bound).le earlier later)
    (value : (Space.Types.space result).Carrier) :
    (atMostWorld keyed order rank bound).le earlier (appendStore later bound value) := by
  unfold appendStore
  refine ⟨?_, fun point above => ?_⟩
  · rw [entries_encode]
    exact Keyed.cacheExtends_trans grown.1 (Keyed.cacheExtends_append _ _ _)
  · rw [entries_encode]
    show Keyed.cacheRead (entries later ++ [(bound, value)]) point = _
    have notBelow : ¬(order.order Carrier.Base.base).lt (rankOf rank (keyPoint keyed point))
        (rankOf rank (keyPoint keyed bound)) := fun below =>
      Measure.Kernel.WellOrder.irrefl _ _ ((order.order Carrier.Base.base).trans below above)
    have different : point ≠ bound := fun same => by
      subst same
      exact Measure.Kernel.WellOrder.irrefl _ _ above
    rw [Keyed.cacheRead_append, grown.2 point notBelow]
    cases read : Keyed.cacheRead (entries earlier) point with
    | inl _ => rfl
    | inr _ =>
        show (if point = bound then Sum.inl value else Sum.inr ()) = Sum.inr ()
        exact ite_eq_right different

/-! ### The clamp on raw keys -/

theorem clamp_toAtomic (store : (Space.Types.space (Store key result)).Carrier)
    (entry : key.denote Carrier.Base.base) :
    Space.Comparison.toAtomic (.memo keyed (.sum .unit output)) (clamp keyed store) entry =
      Space.Comparison.toAtomic (.sum .unit output)
        (Sum.elim (fun held => Sum.inr held) (fun _ => Sum.inl ())
          (Keyed.cacheRead (entries store) (Space.Comparison.ofAtomic keyed.firstOrder entry))) := by
  show Space.Comparison.toAtomic (.sum .unit output)
    (clamp keyed store (Space.Comparison.ofAtomic keyed.firstOrder entry)) = _
  rw [clamp_apply]
  rfl

theorem clamp_same {bound : (Space.Types.space key).Carrier}
    {earlier later : (Space.Types.space (Store key result)).Carrier}
    (grown : (belowWorld keyed order rank bound).le earlier later) (entry : key.denote Carrier.Base.base)
    (notBelow : ¬(order.order Carrier.Base.base).lt (rankOf rank entry) (rankOf rank (keyPoint keyed bound))) :
    Space.Comparison.toAtomic (.memo keyed (.sum .unit output)) (clamp keyed later) entry =
      Space.Comparison.toAtomic (.memo keyed (.sum .unit output)) (clamp keyed earlier) entry := by
  rw [clamp_toAtomic keyed output, clamp_toAtomic keyed output, grown.2 _ (by
    unfold keyPoint
    rw [Space.Comparison.toAtomic_ofAtomic]
    exact notBelow)]

theorem clamp_append {later : (Space.Types.space (Store key result)).Carrier}
    {bound : (Space.Types.space key).Carrier} (value : (Space.Types.space result).Carrier)
    (missing : Keyed.cacheRead (entries later) bound = Sum.inr ()) :
    Space.Comparison.toAtomic (.memo keyed (.sum .unit output))
        (clamp keyed (appendStore later bound value)) =
      Measure.Kernel.Residual.pin (keyPoint keyed bound) (Space.Comparison.toAtomic output value)
        (Space.Comparison.toAtomic (.memo keyed (.sum .unit output)) (clamp keyed later)) := by
  funext entry
  rw [clamp_toAtomic keyed output]
  unfold appendStore
  rw [entries_encode]
  show Space.Comparison.toAtomic (.sum .unit output) (Sum.elim _ _
    (Keyed.cacheRead (entries later ++ [(bound, value)]) _)) = _
  rw [Keyed.cacheRead_append]
  by_cases same : entry = keyPoint keyed bound
  · subst same
    rw [Measure.Kernel.Residual.pin_same]
    unfold keyPoint
    rw [Space.Comparison.ofAtomic_toAtomic, missing]
    show Space.Comparison.toAtomic (.sum .unit output)
      (Sum.elim _ _ (if bound = bound then Sum.inl value else Sum.inr ())) = _
    rw [ite_eq_left rfl]
    rfl
  · rw [Measure.Kernel.Residual.pin_other same, clamp_toAtomic keyed output]
    have different : Space.Comparison.ofAtomic keyed.firstOrder entry ≠ bound := fun equal => same (by
      rw [← equal]
      unfold keyPoint
      rw [Space.Comparison.toAtomic_ofAtomic])
    cases read : Keyed.cacheRead (entries later) (Space.Comparison.ofAtomic keyed.firstOrder entry) with
    | inl _ => rfl
    | inr _ =>
        show Space.Comparison.toAtomic (.sum .unit output)
          (Sum.elim _ _ (if Space.Comparison.ofAtomic keyed.firstOrder entry = bound then Sum.inl value
            else Sum.inr ())) = _
        rw [ite_eq_right different]

/-! ### Tables below a key -/

theorem lower_apply (bound : key.denote Carrier.Base.base)
    (table : (Space.Types.space (.arrow key result)).Carrier) (point : (Space.Types.space key).Carrier) :
    lower keyed output order rank bound table point =
      if (order.order Carrier.Base.base).lt (rankOf rank (keyPoint keyed point)) (rankOf rank bound)
      then Sum.inr (table point) else Sum.inl () := by
  show Space.Comparison.ofAtomic (.sum .unit output)
    (Measure.Kernel.lowerTable (order.order Carrier.Base.base) (rankOf rank) (rankOf rank bound)
      (Space.Comparison.toAtomic (.memo keyed output) table) (keyPoint keyed point)) = _
  by_cases below : (order.order Carrier.Base.base).lt (rankOf rank (keyPoint keyed point))
      (rankOf rank bound)
  · rw [Measure.Kernel.lowerTable_below below, ite_eq_left below]
    show Sum.inr (Space.Comparison.ofAtomic output (Space.Comparison.toAtomic output
      (table (Space.Comparison.ofAtomic keyed.firstOrder (keyPoint keyed point))))) = _
    unfold keyPoint
    rw [Space.Comparison.ofAtomic_toAtomic, Space.Comparison.ofAtomic_toAtomic]
  · rw [Measure.Kernel.lowerTable_above below, ite_eq_right below]
    rfl

theorem sourceRun_read {State Material Value Observed : Space SFinite.realSource}
    (realize : Hom State (SFinite.object Material)) (read : Hom Material Value)
    (continuation : Hom (Space.product Value Material) (SFinite.object Observed)) (state : State.Carrier) :
    Simulate.sourceRun realize (Hom.comp (SFinite.unit _) read) continuation state =
      SFinite.bind (realize state) (Hom.comp continuation (Space.pair read (Hom.identity _))) := by
  unfold Simulate.sourceRun
  refine SFinite.bind_congr rfl fun material => ?_
  rw [SFinite.bindContext_apply]
  exact SFinite.pure_bind _ _

variable (rankSafe : Safe rank Measure.Set.univ)
  {body : Code (key :: Masked key result :: base) .prob result} (bodySafe : Safe body Measure.Set.univ)

theorem bind_bodyRealize (input : (Space.Types.environment (bodyBase base key result)).Carrier)
    (store : (Space.Types.space (Store key result)).Carrier) {codomain : Space SFinite.realSource}
    (kernel : Hom (Space.Types.space (Masked key result)) (SFinite.object codomain)) :
    SFinite.bind (bodyRealize keyed output order rank bodySafe input store) kernel =
      SFinite.bind (Space.Monad.Laws.embed .prob _
          (residualAt keyed output order rank bodySafe input.2.2 store))
        (Hom.comp kernel (lower keyed output order rank (keyPoint keyed input.1))) := by
  show SFinite.bind (SFinite.ofProbability (Probability.map _ _)) kernel = _
  rw [SFinite.ofProbability_map, SFinite.bind_map]
  rfl

/-- The table's law given a store, as material. -/
noncomputable def tableLaw (input : (Space.Types.environment base).Carrier) :
    Hom (Sound.StoreSpace (Store key result)) (SFinite.object (Sound.TableSpace (carried key result))) :=
  Hom.comp (Space.Monad.Laws.embed .prob _) (residualAt keyed output order rank bodySafe input)

/-- A fetched value at the store its fetch leaves: the table's value there is
the fetched one, and the store holds it at the key. -/
def HeldAt (bound : (Space.Types.space key).Carrier) :
    Hom (Sound.TableSpace (carried key result)) (Space.Types.space result) →
      (Space.Types.space result).Carrier → (Sound.StoreSpace (Store key result)).Carrier → Prop :=
  fun value value' state =>
    Simulate.Realizes (Space.first (Space.Types.space result) (Sound.TableSpace (carried key result)))
        value value' state ∧
      Keyed.cacheRead (entries state) bound = Sum.inl value'

/-- A probability fetch reads the table at a key: from every store, calling it
at the key simulates reading the table there, leaves a store that holds what it
returns, and grows the store only at keys ranked at most the key. -/
def Fetches (input : (Space.Types.environment base).Carrier)
    (call : Hom (Space.Types.space (FetchState key result))
      (Space.Monad.laws .prob (Space.Types.space (.product result (Store key result)))))
    (bound : (Space.Types.space key).Carrier) : Prop :=
  ∀ store, Simulate.Square Simulate.Observation.equal (tableLaw keyed output order rank bodySafe input)
    (atMostWorld keyed order rank bound) (HeldAt bound)
    (Hom.comp (SFinite.unit _) (tableAt bound))
    (Hom.comp (Space.Monad.Laws.embed .prob _)
      (Hom.comp call (Space.pair (Hom.constant _ _ bound) (Hom.identity _)))) store

/-! ### The ranked fetch morphism -/

/-- The rank morphism on `FetchState` passed to `Space.Ranking.rankFixStates`. -/
noncomputable def fetchRankHom :
    Hom (Space.Types.space (FetchState key result)) (Space.Types.space rankTy) :=
  Hom.comp (Safe.meaningOn (fetchRank (result := result) rank) Measure.Set.univ
      (fetchRank_safe rank rankSafe))
    (Safe.Region.closedState (FetchState key result))

/-- A pure rank read through `fetchRankHom` agrees with `rankOf` at the state's key. -/
theorem fetchRankValue_eq_rankOf (pure : Pure rank)
    (state : (Space.Types.space (FetchState key result)).Carrier) :
    Space.Ranking.rankValue order (fetchRankHom rank rankSafe) state =
      rankOf rank (keyPoint keyed state.1) := by
  have meaningEq : fetchRankHom rank rankSafe state =
      Safe.Meaning.meaning rank rankSafe (state.1, ()) :=
    (Safe.Meaning.meaningOn_eq_meaning (fetchRank (result := result) rank)
        (fetchRank_safe rank rankSafe) (fetchRank_safe rank rankSafe) ⟨(state, ()), trivial⟩).trans
      (fetchRank_apply rank rankSafe state)
  show Space.Comparison.toAtomic order.key.firstOrder (fetchRankHom rank rankSafe state) = _
  rw [meaningEq]
  have related := Safe.Relation.meaning_related rank pure rankSafe (state.1, ())
    (keyPoint keyed state.1, ())
    ⟨(FirstOrder.Values.related_iff_toAtomic keyed.firstOrder state.1 _).mpr rfl, trivial⟩
  have atomicEq := (FirstOrder.Values.related_iff_toAtomic order.key.firstOrder _ _).mp related
  rw [Phrase.eval_eq_evalV] at atomicEq
  exact atomicEq

/-- The body morphism on `(FetchState, (Again, univ.space))` passed to `rankFixStates`. -/
noncomputable def fetchBodyHom
    {step : Code (missContext base key result) .prob (.product result (Store key result))}
    (stepSafe : Safe step Measure.Set.univ) :
    Hom (Space.product (Space.Types.space (FetchState key result))
        (Space.product (Space.Types.space (Again key result))
          (Safe.Region.space (Measure.Set.univ : Safe.Region base))))
      (Space.Monad.laws .prob (Space.Types.space (.product result (Store key result)))) :=
  Hom.comp
    (Safe.meaningOn (fetchStep keyed step) _
      (Safe.safe_restrict _ (fun _ _ => trivial) (fetchStep_safe keyed stepSafe)))
    (Safe.Region.foldMap (Measure.Set.univ : Safe.Region base) (Again key result) (FetchState key result))

theorem fetchBodyHom_apply
    {step : Code (missContext base key result) .prob (.product result (Store key result))}
    (stepSafe : Safe step Measure.Set.univ)
    (state : (Space.Types.space (FetchState key result)).Carrier)
    (again : (Space.Types.space (Again key result)).Carrier)
    (input : (Space.Types.environment base).Carrier) :
    fetchBodyHom keyed stepSafe (state, (again, ⟨input, trivial⟩)) =
      Safe.Meaning.meaning (fetchStep keyed step) (fetchStep_safe keyed stepSafe)
        (state, (again, input)) :=
  Safe.Meaning.meaningOn_eq_meaning (fetchStep keyed step) (fetchStep_safe keyed stepSafe)
    (Safe.safe_restrict _ (fun _ _ => trivial) (fetchStep_safe keyed stepSafe))
    ⟨(state, (again, input)), trivial⟩

/-- The ranked fixed point of `fetchStep` at an outer environment. -/
noncomputable def rankFetchAt
    {step : Code (missContext base key result) .prob (.product result (Store key result))}
    (stepSafe : Safe step Measure.Set.univ)
    (input : (Space.Types.environment base).Carrier) :
    Hom (Space.Types.space (FetchState key result))
      (Space.Monad.laws .prob (Space.Types.space (.product result (Store key result)))) :=
  Hom.comp
    (Space.Ranking.rankFixStates order .prob (fetchRankHom rank rankSafe)
      (fetchBodyHom keyed stepSafe))
    (Space.pair (Hom.identity _) (Hom.constant _ _ ⟨input, trivial⟩))

/-- The masked `Again` handle that `rankFixStates` supplies to `fetchStep` at `(bound, store)`. -/
noncomputable def rankFetchMask
    {step : Code (missContext base key result) .prob (.product result (Store key result))}
    (stepSafe : Safe step Measure.Set.univ)
    (input : (Space.Types.environment base).Carrier)
    (state : (Space.Types.space (FetchState key result)).Carrier) :
    (Space.Types.space (Again key result)).Carrier :=
  Space.Ranking.rankMask order .prob (.product result (Store key result))
    (fetchRankHom rank rankSafe)
    (Hom.comp (Space.Ranking.wrapResult .prob (.product result (Store key result)))
      (Space.Ranking.rankFixStates order .prob (fetchRankHom rank rankSafe)
        (fetchBodyHom keyed stepSafe)))
    (state, ⟨input, trivial⟩)

theorem rankFetchAt_unfold
    {step : Code (missContext base key result) .prob (.product result (Store key result))}
    (stepSafe : Safe step Measure.Set.univ)
    (input : (Space.Types.environment base).Carrier)
    (state : (Space.Types.space (FetchState key result)).Carrier) :
    rankFetchAt keyed order rank rankSafe stepSafe input state =
      Safe.Meaning.meaning (fetchStep keyed step) (fetchStep_safe keyed stepSafe)
        (state, (rankFetchMask keyed order rank rankSafe stepSafe input state, input)) :=
  (Space.Ranking.rankFixStates_unfold order .prob (fetchRankHom rank rankSafe)
      (fetchBodyHom keyed stepSafe) state ⟨input, trivial⟩).trans
    (fetchBodyHom_apply keyed stepSafe state _ input)

/-- Below a key whose lower keys `rankFetchAt` reads, `maskedFetch` of
`rankFetchMask` is admitted by `bodyModel`. -/
theorem bodyAdmits_rankFix
    {step : Code (missContext base key result) .prob (.product result (Store key result))}
    (stepSafe : Safe step Measure.Set.univ)
    (pure : Pure rank)
    (input : (Space.Types.environment base).Carrier)
    (bound : (Space.Types.space key).Carrier)
    (store0 : (Space.Types.space (Store key result)).Carrier)
    (lowerFetches : ∀ point,
      (order.order Carrier.Base.base).lt (rankOf rank (keyPoint keyed point))
          (rankOf rank (keyPoint keyed bound)) →
        Fetches keyed output order rank bodySafe input
          (rankFetchAt keyed order rank rankSafe stepSafe input) point) :
    (bodyModel keyed output order rank bodySafe).admits
      (bound,
        Safe.Meaning.meaning
          (maskedFetch (.tail (.tail .head) :
            Var (.unit :: FetchState key result :: Again key result :: base) (Again key result)))
          (maskedFetch_safe _)
          ((), (bound, store0),
            rankFetchMask keyed order rank rankSafe stepSafe input (bound, store0), input),
        input) := by
  intro point store
  apply Simulate.Square.mono (values := Simulate.Realizes (Space.first _ _))
    (fun value value' later related => (V.pure _ _ value value' later).mpr related)
  intro Observed continuation continuation' related
  rw [sourceRun_read]
  let fetchVal := Safe.Meaning.meaning
    (maskedFetch (.tail (.tail .head) :
      Var (.unit :: FetchState key result :: Again key result :: base) (Again key result)))
    (maskedFetch_safe _)
    ((), (bound, store0),
      rankFetchMask keyed order rank rankSafe stepSafe input (bound, store0), input)
  show _ = SFinite.bind (Space.Monad.Laws.embed .prob _
    ((show Hom (Space.Types.space (FetchState key result))
        (Space.Monad.laws .prob (Space.Types.space (.product (.sum .unit result) (Store key result)))) from
      fetchVal) (point, store))) continuation'
  by_cases below : (order.order Carrier.Base.base).lt (rankOf rank (keyPoint keyed point))
      (rankOf rank (keyPoint keyed bound))
  · have maskLt : rankFetchMask keyed order rank rankSafe stepSafe input (bound, store0)
        (point, store) =
        Space.Ranking.wrapResult .prob (.product result (Store key result))
          (rankFetchAt keyed order rank rankSafe stepSafe input (point, store)) := by
      apply Space.Ranking.rankMask_lt
        (parameter := Safe.Region.space (Measure.Set.univ : Safe.Region base))
        order .prob (.product result (Store key result))
        (fetchRankHom rank rankSafe) _ ⟨input, trivial⟩
      rw [fetchRankValue_eq_rankOf keyed order rank rankSafe pure (point, store),
        fetchRankValue_eq_rankOf keyed order rank rankSafe pure (bound, store0)]
      exact below
    have embedEq := maskedFetch_inr
      (.tail (.tail .head) :
        Var (.unit :: FetchState key result :: Again key result :: base) (Again key result))
      ((), (bound, store0),
        rankFetchMask keyed order rank rankSafe stepSafe input (bound, store0), input)
      (point, store) (rankFetchAt keyed order rank rankSafe stepSafe input (point, store)) maskLt
    rw [embedEq, bind_bodyRealize, SFinite.bind_assoc]
    have square := lowerFetches point below store
      (Hom.comp continuation (Space.pair (Hom.comp (Space.inr _ _) (Space.first _ _))
        (Hom.comp (lower keyed output order rank (keyPoint keyed bound)) (Space.second _ _))))
      (Hom.comp continuation' (Space.pair (Hom.comp (Space.inr _ _) (Space.first _ _)) (Space.second _ _)))
      (fun value value' later above held => by
        obtain ⟨realizes, _⟩ := held
        subst realizes
        refine Eq.trans ?_ (related (Hom.constant _ _ (Sum.inr value')) (Sum.inr value') later
          (belowWorld_of_atMost keyed order rank below above) rfl)
        rw [bind_bodyRealize]
        rfl)
    rw [sourceRun_read] at square
    refine Eq.trans ?_ (square.trans ?_)
    · refine SFinite.bind_congr rfl fun table => ?_
      show continuation (lower keyed output order rank (keyPoint keyed bound) table point,
        lower keyed output order rank (keyPoint keyed bound) table) = _
      rw [lower_apply, ite_eq_left below]
      rfl
    · unfold Simulate.targetRun
      refine SFinite.bind_congr rfl fun outcome => ?_
      show _ = SFinite.bind (shown outcome) continuation'
      rw [shown_apply, SFinite.pure_bind]
      rfl
  · have maskNotLt : rankFetchMask keyed order rank rankSafe stepSafe input (bound, store0)
        (point, store) =
        Space.Ranking.blankLaw .prob (.product result (Store key result)) := by
      apply Space.Ranking.rankMask_not_lt
        (parameter := Safe.Region.space (Measure.Set.univ : Safe.Region base))
        order .prob (.product result (Store key result))
        (fetchRankHom rank rankSafe) _ ⟨input, trivial⟩
      rw [fetchRankValue_eq_rankOf keyed order rank rankSafe pure (point, store),
        fetchRankValue_eq_rankOf keyed order rank rankSafe pure (bound, store0)]
      exact below
    have embedEq := maskedFetch_inl
      (.tail (.tail .head) :
        Var (.unit :: FetchState key result :: Again key result :: base) (Again key result))
      ((), (bound, store0),
        rankFetchMask keyed order rank rankSafe stepSafe input (bound, store0), input)
      (point, store) maskNotLt
    have rhsEq : SFinite.bind
        (Space.Monad.Laws.embed .prob _
          ((show Hom (Space.Types.space (FetchState key result))
              (Space.Monad.laws .prob (Space.Types.space (.product (.sum .unit result) (Store key result)))) from
            fetchVal) (point, store))) continuation' =
        continuation' (Sum.inl (), store) :=
      (congrArg (fun law => SFinite.bind law continuation') embedEq).trans
        (SFinite.pure_bind _ continuation')
    refine Eq.trans ?_ rhsEq.symm
    rw [bind_bodyRealize]
    refine Eq.trans ?_ (related (Hom.constant _ _ (Sum.inl ())) (Sum.inl ()) store
      ((belowWorld keyed order rank bound).refl store) rfl)
    rw [bind_bodyRealize]
    refine SFinite.bind_congr rfl fun table => ?_
    show continuation (lower keyed output order rank (keyPoint keyed bound) table point,
      lower keyed output order rank (keyPoint keyed bound) table) = _
    rw [lower_apply, ite_eq_right below]
    rfl

/-- A ranked fetch whose step is the swapped translation of the body reads the
table at every key, when the translation simulates the body. -/
theorem fetches_rankFix (input : (Space.Types.environment base).Carrier)
    {step : Code (missContext base key result) .prob (.product result (Store key result))}
    (stepSafe : Safe step Measure.Set.univ)
    {renamed : Code (Masked key result :: bodyBase base key result) .prob result}
    (renamedSafe : Safe renamed Measure.Set.univ)
    (renamedMeaning : ∀ masked point fetch,
      Safe.Meaning.meaning renamed renamedSafe (masked, point, fetch, input) =
        Safe.Meaning.meaning body bodySafe (point, masked, input))
    {translated : Code (Store key result :: bodyBase base key result) .prob (.product result (Store key result))}
    (translatedSafe : Safe translated Measure.Set.univ)
    (sharpens : Sharpens missSwap translated step)
    (simulation : Typed.CodeSimulation (bodyModel keyed output order rank bodySafe)
      (Hole.here : Hole (bodyCarried key result) (bodyBase base key result)
        (Masked key result :: bodyBase base key result) (bodyBase base key result))
      .reads (Latent.fill .pure result) (Latent.passing_fill_pure _ result) renamed translated)
    (pure : Pure rank)
    (bound : (Space.Types.space key).Carrier) :
    Fetches keyed output order rank bodySafe input
      (rankFetchAt keyed order rank rankSafe stepSafe input) bound := by
  refine (InvImage.wf (fun point : (Space.Types.space key).Carrier => rankOf rank (keyPoint keyed point))
    (order.order Carrier.Base.base).wf).induction bound ?_
  intro bound ranked store Observed continuation continuation' related
  rw [sourceRun_read]
  show _ = SFinite.bind
    (Space.Monad.Laws.embed .prob _
      (rankFetchAt keyed order rank rankSafe stepSafe input (bound, store)))
    continuation'
  rw [rankFetchAt_unfold]
  cases read : Keyed.cacheRead (entries store) bound with
  | inl held =>
      rw [fetchStep_hit keyed stepSafe bound store _ input held read, SFinite.pure_bind]
      refine Eq.trans ?_ (related (Hom.constant _ _ held) held store
        ((atMostWorld keyed order rank bound).refl store) ⟨rfl, read⟩)
      exact bind_held keyed output (order.order Carrier.Base.base) (rankOf rank)
        (Safe.Meaning.meaning body bodySafe) input (clamp keyed store) bound held
        (by rw [clamp_apply, read]; rfl) continuation
  | inr hidden =>
      cases hidden
      rw [fetchStep_miss keyed stepSafe bound store _ input read]
      let fetchVal := Safe.Meaning.meaning
        (maskedFetch (.tail (.tail .head) :
          Var (.unit :: FetchState key result :: Again key result :: base) (Again key result)))
        (maskedFetch_safe _)
        ((), (bound, store),
          rankFetchMask keyed order rank rankSafe stepSafe input (bound, store), input)
      have stepMeaning :
          Safe.Meaning.meaning step stepSafe
            (store, bound, fetchVal, (), (bound, store),
              rankFetchMask keyed order rank rankSafe stepSafe input (bound, store), input) =
          Safe.Meaning.meaning translated translatedSafe (store, bound, fetchVal, input) :=
        sharpens.meaning_miss translatedSafe stepSafe store bound fetchVal (bound, store) _ input
      rw [stepMeaning, SFinite.bind_assoc]
      have admits := bodyAdmits_rankFix keyed output order rank rankSafe bodySafe stepSafe pure
        input bound store ranked
      have square := @simulation renamedSafe translatedSafe
        (bound, fetchVal, input)
        (by rw [Sound.lowered_here]; exact admits) store
        (Space.pair (Hom.identity _) (Hom.constant _ _ (bound, fetchVal, input)))
        rfl
      rw [Sound.lowered_here] at square
      have run := Simulate.Square.mono (wider := Simulate.Realizes (Space.first _ _))
        (fun value value' later related => (V.pure _ _ value value' later).mp related) square
        (Hom.comp (aboveThen keyed output (order.order Carrier.Base.base) (rankOf rank)
            (Safe.Meaning.meaning body bodySafe) input (clamp keyed store) bound continuation)
          (Space.swap _ _))
        (Hom.comp continuation' (appended bound))
        (fun value value' later grown realizes => by
          subst realizes
          have missLater : Keyed.cacheRead (entries later) bound = Sum.inr () :=
            (grown.2 bound (fun less => Measure.Kernel.WellOrder.irrefl _ _ less)).trans read
          have heldLater : Keyed.cacheRead (entries (appendStore later bound value')) bound = Sum.inl value' := by
            unfold appendStore
            rw [entries_encode]
            show Keyed.cacheRead (entries later ++ [(bound, value')]) bound = _
            rw [Keyed.cacheRead_append, missLater]
            show (if bound = bound then Sum.inl value' else Sum.inr ()) = _
            exact ite_eq_left rfl
          refine Eq.trans ?_ ((related (Hom.constant _ _ value') value' (appendStore later bound value')
            (atMost_append keyed order rank grown value') ⟨rfl, heldLater⟩).trans ?_)
          · refine (bind_bodyRealize keyed output order rank bodySafe
              (bound, fetchVal, input) later _).trans ?_
            refine Eq.trans ?_ (bind_pin keyed output (order.order Carrier.Base.base) (rankOf rank)
              (Safe.Meaning.meaning body bodySafe) input (clamp keyed store)
              (clamp keyed later) (clamp keyed (appendStore later bound value')) bound value'
              (fun entry notBelow => clamp_same keyed output order rank grown entry notBelow)
              (clamp_append keyed output value' missLater)
              (Hom.comp continuation (Space.pair (Hom.constant _ _ value') (Hom.identity _)))).symm
            refine SFinite.bind_congr rfl fun table => ?_
            simp only [Hom.comp_apply]
            unfold aboveThen
            rw [SFinite.bindContext_apply, SFinite.bindContext_apply]
            rfl
          · show _ = continuation' (appended bound (value', later))
            rw [appended_apply]
            rfl)
      refine Eq.trans ?_ (run.trans ?_)
      · refine (bind_split keyed output (order.order Carrier.Base.base) (rankOf rank)
          (Safe.Meaning.meaning body bodySafe) input (clamp keyed store) bound
          (by rw [clamp_apply, read]; rfl) continuation).trans ?_
        unfold Simulate.sourceRun
        refine Eq.trans ?_ (bind_bodyRealize keyed output order rank bodySafe
          (bound, fetchVal, input) store _).symm
        refine SFinite.bind_congr rfl fun table => ?_
        simp only [Hom.comp_apply]
        unfold drawThen
        rw [SFinite.bindContext_apply, SFinite.bindContext_apply]
        refine SFinite.bind_congr ?_ fun value => rfl
        simp only [Hom.comp_apply]
        exact congrArg _ (renamedMeaning (lower keyed output order rank (keyPoint keyed bound) table) bound
          fetchVal).symm
      · unfold Simulate.targetRun
        refine SFinite.bind_congr rfl fun outcome => ?_
        show _ = SFinite.bind (SFinite.pure _ (appended bound outcome)) continuation'
        rw [SFinite.pure_bind]
        rfl

end RePPL.Ch.Meaning.Memo.Recursive
