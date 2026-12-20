module

public import RePPL.Ch.Meaning.Memo.Recursive.Fetch

@[expose] public section

set_option autoImplicit false

/-!
# Allocating a recursive table

`bind (memRec keyed order rank body) rest` rewrites to a fetch bound before
the rest's store-passing translation run from the empty store
(`allocation_lawRefines`). The fetch (`fetchValue`) is `Code.rankFix` of the
fetch's step from its argument, ranked by `fetchRank rank`: a held key returns
its value, and a missing key runs the swapped translation of the body and holds
what it returns.

`rankFetchAt` at a key and a store simulates reading the table there
(`Steps.square`, from `fetches_rankFix`), whose law given a store is the
residual of the store's clamp; the residual does not see the weakening
(`residual_congr_at`). So the fetch is admitted by the rest's model
(`outerAdmits`), where stores grow by extension, and the rest's simulation
from the empty store, whose residual is the table, gives the program's law
(`allocation_embed`).
-/

namespace RePPL.Ch.Meaning.Memo.Recursive

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Syntax.Binding Translate FirstOrder.MemoCache

/-! ### The residual at a weakened body -/

theorem residual_congr_at {key result : Ty} (keyed : Key key) (output : Syntax.FirstOrder result)
    {ι : Type} (order : Measure.Kernel.WellOrder ι) (rank : key.denote Carrier.Base.base → ι)
    {first second : Space SFinite.realSource}
    (left : Hom (Space.product (Space.Types.space key) (Space.product (Space.Types.space (Masked key result)) first))
      (Space.Monad.laws .prob (Space.Types.space result)))
    (right : Hom (Space.product (Space.Types.space key) (Space.product (Space.Types.space (Masked key result)) second))
      (Space.Monad.laws .prob (Space.Types.space result)))
    (firstPoint : first.Carrier) (secondPoint : second.Carrier)
    (masked : (Space.Types.space (Masked key result)).Carrier)
    (equal : ∀ point lower, left (point, lower, firstPoint) = right (point, lower, secondPoint)) :
    Space.RecursiveMemo.residual keyed output order rank left (firstPoint, masked) =
      Space.RecursiveMemo.residual keyed output order rank right (secondPoint, masked) := by
  unfold Space.RecursiveMemo.residual
  simp only [Hom.comp_apply]
  refine congrArg _ ?_
  change QuasiBorel.Probability.StandardBorel.ofGiry _ ⟨_, _⟩ = QuasiBorel.Probability.StandardBorel.ofGiry _ ⟨_, _⟩
  refine congrArg _ (Subtype.ext ?_)
  exact QuasiBorel.Probability.recursiveResidualKernel_congr_at order rank _ _ _ _ _ _ _ _ _ _ _ _
    fun point lower => congrArg (QuasiBorel.Probability.map (Space.Comparison.toAtomic output)).toFun
      (equal _ _)

/-! ### Squares -/

theorem square_world_mono {State Material Value Value' : Space SFinite.realSource}
    {realize : Hom State (SFinite.object Material)} {small world : Simulate.World State}
    {values : Hom Material Value → Value'.Carrier → State.Carrier → Prop}
    {source : Hom Material (SFinite.object Value)} {target : Hom State (SFinite.object (Space.product Value' State))}
    {start : State.Carrier} (widens : ∀ earlier later, small.le earlier later → world.le earlier later)
    (square : Simulate.Square Simulate.Observation.equal realize small values source target start) :
    Simulate.Square Simulate.Observation.equal realize world values source target start :=
  fun continuation continuation' related => square continuation continuation'
    fun value value' later grown => related value value' later (widens _ _ grown)

theorem square_target_at {State Material Value Value' : Space SFinite.realSource}
    {realize : Hom State (SFinite.object Material)} {world : Simulate.World State}
    {values : Hom Material Value → Value'.Carrier → State.Carrier → Prop}
    {source : Hom Material (SFinite.object Value)}
    {target target' : Hom State (SFinite.object (Space.product Value' State))} {start : State.Carrier}
    (agree : target start = target' start)
    (square : Simulate.Square Simulate.Observation.equal realize world values source target start) :
    Simulate.Square Simulate.Observation.equal realize world values source target' start := by
  intro Observed continuation continuation' related
  have run := square continuation continuation' related
  unfold Simulate.targetRun at run ⊢
  rw [← agree]
  exact run

variable {base : Ctx} {key result rankTy : Ty} (keyed : Key key)
  (output : Syntax.FirstOrder result)
  (order : RankType rankTy) (rank : Val [key] rankTy)

/-! ### The outer fetch -/

/-- What the program after a recursive table reads it through: a fetch from a
key and a store to the key's value and the store. -/
abbrev Outer (key result : Ty) : Ty := Evaluation.Arrow (Store key result) .reads key result

/-- Where the fetch's step runs: the fetch's argument above the outer environment. -/
abbrev fetchBase (base : Ctx) (key result : Ty) : Ctx := FetchState key result :: base

/-- The fetch: `Code.rankFix` of its step from the argument, ranked by `fetchRank rank`. -/
def fetchValue (step : Code (missContext (fetchBase base key result) key result) .prob
    (.product result (Store key result))) : Val base (Outer key result) :=
  .lam (.thunk (.rankFix order (fetchRank rank) (.var .head) (fetchStep keyed step)))

/-- A fetch as a kernel from its argument. -/
noncomputable def fetchHom (fetch : (Space.Types.space (Outer key result)).Carrier) :
    Hom (Space.Types.space (FetchState key result))
      (Space.Monad.laws .prob (Space.Types.space (.product result (Store key result)))) :=
  fetch

variable {step : Code (missContext (fetchBase base key result) key result) .prob (.product result (Store key result))}

theorem rankFix_safe (rankSafe : Safe rank Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ) :
    Safe (Code.rankFix order (fetchRank rank) (.var .head) (fetchStep keyed step)) Measure.Set.univ :=
  Safe.rankFixOn order (fetchRank_safe rank rankSafe) (Safe.var _)
    (Safe.safe_restrict _ (fun _ _ => trivial) (fetchStep_safe keyed stepSafe))

theorem rankFix_meaning (rankSafe : Safe rank Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (fixSafe : Safe (Code.rankFix order (fetchRank rank) (.var .head) (fetchStep keyed step)) Measure.Set.univ)
    (state : (Space.Types.space (FetchState key result)).Carrier) (input : (Space.Types.environment base).Carrier) :
    Safe.Meaning.meaning (Code.rankFix order (fetchRank rank) (.var .head) (fetchStep keyed step))
        fixSafe (state, input) =
      rankFetchAt keyed order rank rankSafe stepSafe (state, input) state := by
  let point : (Safe.Region.space (Measure.Set.univ : Safe.Region (fetchBase base key result))).Carrier :=
    ⟨(state, input), trivial⟩
  refine (Safe.Meaning.meaningOn_eq_meaning _ fixSafe fixSafe point).symm.trans ?_
  refine (Safe.rankFixOn_apply order (fetchRank rank) (.var .head) (fetchStep keyed step)
    fixSafe point).trans ?_
  refine (Space.Ranking.rankFixValue_apply order .prob _ _ _ point).trans ?_
  let headVar : Var (fetchBase base key result) (FetchState key result) := .head
  have initEq : Safe.meaningOn (Phrase.var headVar)
      Measure.Set.univ fixSafe.rankFix_init point = state :=
    (Safe.Meaning.meaningOn_eq_meaning (Phrase.var headVar) (Safe.var headVar) fixSafe.rankFix_init
        point).trans
      (Safe.Values.var_apply headVar (Safe.var headVar) (state, input))
  rw [initEq]
  rfl

variable (rankSafe : Safe rank Measure.Set.univ)
  {body : Code (key :: Masked key result :: base) .prob result} (bodySafe : Safe body Measure.Set.univ)

theorem tableLaw_weaken {weakened : Code (key :: Masked key result :: fetchBase base key result) .prob result}
    (weakenedSafe : Safe weakened Measure.Set.univ)
    (weakenedMeaning : ∀ point masked state input,
      Safe.Meaning.meaning weakened weakenedSafe (point, masked, state, input) =
        Safe.Meaning.meaning body bodySafe (point, masked, input))
    (state : (Space.Types.space (FetchState key result)).Carrier) (input : (Space.Types.environment base).Carrier) :
    tableLaw keyed output order rank weakenedSafe (state, input) =
      tableLaw keyed output order rank bodySafe input :=
  Hom.ext fun _ => congrArg (Space.Monad.Laws.embed .prob _).toFun
    (residual_congr_at keyed output _ _ _ _ _ _ _ fun point masked => weakenedMeaning point masked state input)

/-- What a recursive table's fetch step needs: it is safe and is the swapped
translation of the body weakened past the fetch's argument, renamed to read its
masked table through a fetch. -/
def Steps (step : Code (missContext (fetchBase base key result) key result) .prob
    (.product result (Store key result))) : Prop :=
  Safe step Measure.Set.univ ∧
  ∃ (weakened : Code (key :: Masked key result :: fetchBase base key result) .prob result)
    (weakenedSafe : Safe weakened Measure.Set.univ)
    (renamed : Code (Masked key result :: bodyBase (fetchBase base key result) key result) .prob result)
    (renamedSafe : Safe renamed Measure.Set.univ)
    (translated : Code (Store key result :: bodyBase (fetchBase base key result) key result) .prob
      (.product result (Store key result))),
    Safe translated Measure.Set.univ ∧
    (∀ point masked state input, Safe.Meaning.meaning weakened weakenedSafe (point, masked, state, input) =
      Safe.Meaning.meaning body bodySafe (point, masked, input)) ∧
    (∀ masked point fetch state input,
      Safe.Meaning.meaning renamed renamedSafe (masked, point, fetch, state, input) =
        Safe.Meaning.meaning weakened weakenedSafe (point, masked, state, input)) ∧
    Sharpens missSwap translated step ∧
    Typed.CodeSimulation (bodyModel keyed output order rank weakenedSafe)
      (Hole.here : Hole (bodyCarried key result) (bodyBase (fetchBase base key result) key result)
        (Masked key result :: bodyBase (fetchBase base key result) key result)
        (bodyBase (fetchBase base key result) key result))
      .reads (Latent.fill .pure result) (Latent.passing_fill_pure _ result) renamed translated

include rankSafe in
/-- The ranked fetch at a key and a store simulates reading the table there,
and leaves a store holding what it returns. -/
theorem Steps.holds (steps : Steps keyed output order rank bodySafe step) (pure : Pure rank)
    (point : (Space.Types.space key).Carrier) (store : (Space.Types.space (Store key result)).Carrier)
    (input : (Space.Types.environment base).Carrier) :
    Simulate.Square Simulate.Observation.equal (tableLaw keyed output order rank bodySafe input)
      (atMostWorld keyed order rank point) (HeldAt point)
      (Hom.comp (SFinite.unit _) (tableAt point))
      (Hom.comp (Space.Monad.Laws.embed .prob _)
        (Hom.comp (rankFetchAt keyed order rank rankSafe steps.1 ((point, store), input))
          (Space.pair (Hom.constant _ _ point) (Hom.identity _)))) store := by
  obtain ⟨stepSafe, weakened, weakenedSafe, renamed, renamedSafe, translated, translatedSafe,
    weakenedMeaning, renamedMeaning, sharpens, simulation⟩ := steps
  have fetches := fetches_rankFix keyed output order rank rankSafe weakenedSafe ((point, store), input)
    stepSafe renamedSafe (fun masked key fetch => renamedMeaning masked key fetch _ _)
    translatedSafe sharpens simulation pure point
  unfold Fetches at fetches
  rw [tableLaw_weaken keyed output order rank bodySafe weakenedSafe weakenedMeaning] at fetches
  intro Observed continuation continuation' related
  exact fetches store continuation continuation' related

include rankSafe in
/-- The ranked fetch at a key and a store simulates reading the table there. -/
theorem Steps.square (steps : Steps keyed output order rank bodySafe step) (pure : Pure rank)
    (point : (Space.Types.space key).Carrier) (store : (Space.Types.space (Store key result)).Carrier)
    (input : (Space.Types.environment base).Carrier) :
    Simulate.Square Simulate.Observation.equal (tableLaw keyed output order rank bodySafe input)
      (atMostWorld keyed order rank point) (Simulate.Realizes (Space.first _ _))
      (Hom.comp (SFinite.unit _) (tableAt point))
      (Hom.comp (Space.Monad.Laws.embed .prob _)
        (Hom.comp (rankFetchAt keyed order rank rankSafe steps.1 ((point, store), input))
          (Space.pair (Hom.constant _ _ point) (Hom.identity _)))) store :=
  Simulate.Square.mono (fun _ _ _ held => held.1)
    (Steps.holds keyed output order rank rankSafe bodySafe steps pure point store input)

omit output bodySafe in
include rankSafe in
theorem fetchValue_safe (stepSafe : Safe step Measure.Set.univ) :
    Safe (fetchValue keyed order rank step) Measure.Set.univ :=
  Safe.lam (Safe.thunk (rankFix_safe keyed order rank rankSafe stepSafe))

omit output bodySafe in
include rankSafe in
theorem fetchValue_embed (stepSafe : Safe step Measure.Set.univ)
    (input : (Space.Types.environment base).Carrier) (state : (Space.Types.space (FetchState key result)).Carrier) :
    Space.Monad.Laws.embed .prob _
        (fetchHom (Safe.Meaning.meaning (fetchValue keyed order rank step)
          (fetchValue_safe keyed order rank rankSafe stepSafe) input) state) =
      Space.Monad.Laws.embed .prob _
        (rankFetchAt keyed order rank rankSafe stepSafe (state, input) state) := by
  have innerSafe := rankFix_safe keyed order rank rankSafe stepSafe
  refine congrArg (Space.Monad.Laws.embed .prob _).toFun ?_
  refine ((Safe.Values.lam_apply _ _ (Safe.thunk innerSafe) input state).trans
    (Safe.Values.thunk_apply _ _ innerSafe _)).trans ?_
  exact rankFix_meaning keyed order rank rankSafe stepSafe innerSafe state input

/-- The model of the program after a recursive table: it reads the table
through the fetch, whose law given a store is the residual of the store's
clamp, and stores grow by extension. -/
noncomputable def outerModel : Typed.Model (carried key result) (Outer key result :: base) :=
  Typed.Called.model (.head : Var (Outer key result :: base) (Outer key result))
    (fun input => tableLaw keyed output order rank bodySafe input.2) (fun _ => storeWorld)

include rankSafe in
/-- The fetch is admitted: at every key and store it simulates reading the table. -/
theorem outerAdmits (steps : Steps keyed output order rank bodySafe step) (pure : Pure rank)
    (input : (Space.Types.environment base).Carrier) :
    (outerModel keyed output order rank bodySafe).admits
      (Safe.Meaning.meaning (fetchValue keyed order rank step)
        (fetchValue_safe keyed order rank rankSafe steps.1) input, input) := by
  intro point store
  refine square_target_at (target := Hom.comp (Space.Monad.Laws.embed .prob _)
      (Hom.comp (rankFetchAt keyed order rank rankSafe steps.1 ((point, store), input))
        (Space.pair (Hom.constant _ _ point) (Hom.identity _)))) ?_ ?_
  · exact (fetchValue_embed keyed order rank rankSafe steps.1 input (point, store)).symm
  refine square_world_mono (small := atMostWorld keyed order rank point) (fun _ _ grown => grown.1) ?_
  exact Simulate.Square.mono (fun value value' later related => (V.pure _ _ value value' later).mpr related)
    (Steps.square keyed output order rank rankSafe bodySafe steps pure point store input)

include rankSafe in

/-! ### From syntax -/

/-- The body beneath the fetch's argument. -/
def bodyWeakening : Renaming (key :: Masked key result :: base) (key :: Masked key result :: fetchBase base key result) :=
  Renaming.lift (Renaming.lift (Renaming.weaken (FetchState key result)))

/-- The body reading its masked table at the hole, beside its key, the fetch, and the fetch's argument. -/
def bodyRenaming :
    Renaming (key :: Masked key result :: base) (Masked key result :: bodyBase (fetchBase base key result) key result)
  | _, .head => .tail .head
  | _, .tail boundVar => maskedRenaming boundVar
where
  maskedRenaming : Renaming (Masked key result :: base)
      (Masked key result :: bodyBase (fetchBase base key result) key result)
    | _, .head => .head
    | _, .tail boundVar => .tail (.tail (.tail (.tail boundVar)))

/-- The rest beneath the fetch. -/
def restWeakening : Renaming (.arrow key result :: base) (.arrow key result :: Outer key result :: base) :=
  Renaming.lift (Renaming.weaken (Outer key result))

/-- A step is the fetch's when it is the swapped translation of the body. -/
theorem steps_of {translated : Code (Store key result :: bodyBase (fetchBase base key result) key result) .prob
      (.product result (Store key result))}
    (translatedSafe : Safe translated Measure.Set.univ)
    (translatesAt : TranslatesAt (Typed.Called.reader (.tail .head :
        Var (bodyBase (fetchBase base key result) key result) (Fetch key result)))
      (Hole.here : Hole (bodyCarried key result) (bodyBase (fetchBase base key result) key result)
        (Masked key result :: bodyBase (fetchBase base key result) key result)
        (bodyBase (fetchBase base key result) key result))
      .reads (Latent.fill .pure result) (Latent.passing_fill_pure _ result) (body.rename bodyRenaming) translated)
    (sharpens : Sharpens missSwap translated step) :
    Steps keyed output order rank bodySafe step := by
  have stepSafe := sharpens.safe translatedSafe
  have weakenedSafe := Safe.rename body bodyWeakening bodySafe
  have weakenedMeaning : ∀ point masked state input,
      Safe.Meaning.meaning (body.rename bodyWeakening) weakenedSafe (point, masked, state, input) =
        Safe.Meaning.meaning body bodySafe (point, masked, input) := fun point masked state input =>
    Safe.Meaning.rename_at body bodySafe bodyWeakening weakenedSafe _ _ fun boundVar => by
      cases boundVar with
      | head => rfl
      | tail boundVar => cases boundVar <;> rfl
  have renamedSafe := Safe.rename body bodyRenaming bodySafe
  refine ⟨stepSafe, body.rename bodyWeakening, weakenedSafe, body.rename bodyRenaming, renamedSafe,
    translated, translatedSafe, weakenedMeaning, fun masked point fetch state input => ?_, sharpens,
    Typed.code_fundamental (bodyModel keyed output order rank weakenedSafe)
      (bodyReads keyed output order rank weakenedSafe) (fun _ _ => SFinite.ofProbability_probability _)
      translatesAt⟩
  refine (Safe.Meaning.rename_at body bodySafe bodyRenaming renamedSafe _ (point, masked, input) fun boundVar => by
    cases boundVar with
    | head => rfl
    | tail boundVar =>
        cases boundVar with
        | head => rfl
        | tail boundVar => rfl).trans (weakenedMeaning point masked state input).symm

omit output bodySafe in
include rankSafe in
/-- The ranked fetch is safe when the body's translation sharpens to its step. -/
theorem fetch_safe_of
    {translated : Code (Store key result :: bodyBase (fetchBase base key result) key result) .prob
      (.product result (Store key result))}
    (translatedSafe : Safe translated Measure.Set.univ)
    (sharpens : Sharpens missSwap translated step) :
    Safe (Code.rankFix order (fetchRank rank) (.var .head) (fetchStep keyed step)) Measure.Set.univ :=
  rankFix_safe keyed order rank rankSafe (sharpens.safe translatedSafe)

/-- A fetch's code, holding a proof of its safety, so a program that holds it
is safe at the fetch by the proof it holds, wherever the program puts the
fetch. -/
def certifiedFetch (code : Code (fetchBase base key result) .prob (.product result (Store key result)))
    (_safe : Safe code Measure.Set.univ) : Code (fetchBase base key result) .prob (.product result (Store key result)) :=
  code

theorem certifiedFetch_safe {code : Code (fetchBase base key result) .prob (.product result (Store key result))}
    {safe : Safe code Measure.Set.univ} : Safe (certifiedFetch code safe) Measure.Set.univ :=
  safe

/-! ### The allocation -/

section Allocation

variable {grade : Grade} {ty : Ty} {rest : Code (.arrow key result :: base) grade ty}
  {rest' : Code (.arrow key result :: Outer key result :: base) grade ty}
  {out : Code (Store key result :: Outer key result :: base) grade (.product ty (Store key result))}

/-- A model of a recursive table read through the outer fetch: the table's law
given the outer environment and a store, and the world stores grow in. -/
abbrev outerAt
    (realize : (Space.Types.environment (Outer key result :: base)).Carrier →
      Hom (Sound.StoreSpace (Store key result)) (SFinite.object (Sound.TableSpace (carried key result))))
    (world : (Space.Types.environment (Outer key result :: base)).Carrier →
      Simulate.World (Sound.StoreSpace (Store key result))) :
    Typed.Model (carried key result) (Outer key result :: base) :=
  Typed.Called.model (.head : Var (Outer key result :: base) (Outer key result)) realize world

variable
  {realize : (Space.Types.environment (Outer key result :: base)).Carrier →
    Hom (Sound.StoreSpace (Store key result)) (SFinite.object (Sound.TableSpace (carried key result)))}
  {world : (Space.Types.environment (Outer key result :: base)).Carrier →
    Simulate.World (Sound.StoreSpace (Store key result))}

theorem allocation_embed (restSafe : Safe rest Measure.Set.univ) (restSafe' : Safe rest' Measure.Set.univ)
    (restMeaning : ∀ table fetch input, Safe.Meaning.meaning rest' restSafe' (table, fetch, input) =
      Safe.Meaning.meaning rest restSafe (table, input))
    (outSafe : Safe out Measure.Set.univ)
    (memSafe : Safe (Code.memRec keyed order rank body) Measure.Set.univ)
    (realizeEmpty : ∀ input, realize input (FirstOrder.List.encode (element := .product key result) []) =
      Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning (Code.memRec keyed order rank body) memSafe input.2))
    (realizeProbability : ∀ input store, (realize input store).val.IsProbability)
    (simulation : Typed.CodeSimulation (outerAt realize world)
      (Hole.here : Hole (carried key result) (Outer key result :: base)
        (.arrow key result :: Outer key result :: base) (Outer key result :: base))
      .reads (Latent.fill .pure ty) (Latent.passing_fill_pure _ ty) rest' out)
    {fetch : Val base (Outer key result)} (fetchSafe : Safe fetch Measure.Set.univ)
    (admits : ∀ input, (outerAt realize world).admits (Safe.Meaning.meaning fetch fetchSafe input, input))
    (safe : Safe (Phrase.bind (Code.memRec keyed order rank body) rest) Measure.Set.univ)
    (input : (Space.Types.environment base).Carrier) :
    Space.Monad.Laws.embed grade (Space.Types.space ty)
        (Safe.Meaning.meaning (project out) (Sound.project_safe outSafe)
          (Safe.Meaning.meaning fetch fetchSafe input, input)) =
      Space.Monad.Laws.embed grade (Space.Types.space ty)
        (Safe.Meaning.meaning (Phrase.bind (Code.memRec keyed order rank body) rest) safe input) := by
  have typedSquare := @simulation restSafe' outSafe
    (Safe.Meaning.meaning fetch fetchSafe input, input)
    (by rw [Sound.lowered_here]; exact admits input)
    (FirstOrder.List.encode (element := .product key result) [])
    (Space.pair (Hom.identity _) (Hom.constant _ _
      (Safe.Meaning.meaning fetch fetchSafe input, input)))
    rfl
  rw [Sound.lowered_here] at typedSquare
  have compared := Simulate.Square.law (realizeProbability _)
    (Simulate.Square.mono (wider := Simulate.Realizes (Space.first _ _))
      (fun value value' later related => (V.pure _ _ value value' later).mp related) typedSquare)
  refine (Sound.project_embed out outSafe (Sound.project_safe outSafe) _).trans (compared.symm.trans ?_)
  refine Eq.trans ?_ (Safe.Meaning.bind_embed_everywhere _ _ safe memSafe restSafe input).symm
  refine SFinite.bind_congr ?_ fun table => ?_
  · exact realizeEmpty _
  · simp only [Hom.comp_apply]
    exact congrArg (Space.Monad.Laws.embed grade _).toFun (restMeaning _ _ _)

/-- ALLOCATE. A recursive table followed by a program that reads it through
a fetch rewrites to the fetch, then the program's store-passing translation
from the empty store. -/
theorem allocation_lawRefines (restSafe : Safe rest Measure.Set.univ) (restSafe' : Safe rest' Measure.Set.univ)
    (restMeaning : ∀ table fetch input, Safe.Meaning.meaning rest' restSafe' (table, fetch, input) =
      Safe.Meaning.meaning rest restSafe (table, input))
    (outSafe : Safe out Measure.Set.univ)
    (memSafe : Safe (Code.memRec keyed order rank body) Measure.Set.univ)
    (realizeEmpty : ∀ input, realize input (FirstOrder.List.encode (element := .product key result) []) =
      Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning (Code.memRec keyed order rank body) memSafe input.2))
    (realizeProbability : ∀ input store, (realize input store).val.IsProbability)
    (simulation : Typed.CodeSimulation (outerAt realize world)
      (Hole.here : Hole (carried key result) (Outer key result :: base)
        (.arrow key result :: Outer key result :: base) (Outer key result :: base))
      .reads (Latent.fill .pure ty) (Latent.passing_fill_pure _ ty) rest' out)
    {fetch : Val base (Outer key result)} (fetchSafe : Safe fetch Measure.Set.univ)
    (admits : ∀ input, (outerAt realize world).admits (Safe.Meaning.meaning fetch fetchSafe input, input)) :
    Rewrite.LawRefines (Phrase.bind (Code.memRec keyed order rank body) rest)
      (Phrase.bind (Code.ret fetch) (project out)) := by
  intro region _
  have everywhere : Safe (Phrase.bind (Code.memRec keyed order rank body) rest) Measure.Set.univ :=
    Safe.bind memSafe restSafe
  have outerSafe : Safe (Phrase.bind (Code.ret fetch) (project out)) Measure.Set.univ :=
    Safe.bind (Safe.ret fetchSafe) (Sound.project_safe outSafe)
  refine ⟨Safe.safe_restrict _ (fun _ _ => trivial) outerSafe, Hom.ext fun point => ?_⟩
  rw [Safe.Meaning.meaningOn_eq_meaning _ outerSafe, Safe.Meaning.meaningOn_eq_meaning _ everywhere]
  refine Space.Monad.Laws.embed_injective _ _ ?_
  refine (Safe.Meaning.bind_embed_everywhere _ _ outerSafe (Safe.ret fetchSafe) (Sound.project_safe outSafe)
    point.val).trans ?_
  rw [Sound.ret_embed _ (Safe.ret fetchSafe) fetchSafe, SFinite.pure_bind]
  exact allocation_embed keyed order rank restSafe restSafe' restMeaning outSafe memSafe realizeEmpty
    realizeProbability simulation fetchSafe admits everywhere point.val

variable (body) in
/-- A fetch supplied for a recursive table: its code is safe, and a model of
the table given a store admits it, one whose law at the empty store is the
table's and is a probability at every store. -/
structure Supplies (code : Code (fetchBase base key result) .prob (.product result (Store key result))) :
    Prop where
  safe : Safe code Measure.Set.univ
  admitted : ∃ (realize : (Space.Types.environment (Outer key result :: base)).Carrier →
        Hom (Sound.StoreSpace (Store key result)) (SFinite.object (Sound.TableSpace (carried key result))))
      (world : (Space.Types.environment (Outer key result :: base)).Carrier →
        Simulate.World (Sound.StoreSpace (Store key result))),
    (∀ (memSafe : Safe (Code.memRec keyed order rank body) Measure.Set.univ) input,
      realize input (FirstOrder.List.encode (element := .product key result) []) =
        Space.Monad.Laws.embed .prob _
          (Safe.Meaning.meaning (Code.memRec keyed order rank body) memSafe input.2)) ∧
    (∀ input store, (realize input store).val.IsProbability) ∧
    ∀ input, (outerAt realize world).admits
      (Safe.Meaning.meaning (Val.lam (.thunk code) : Val base (Outer key result))
        (Safe.lam (Safe.thunk safe)) input, input)

/-- ALLOCATE with a supplied fetch: the rest beneath the fetch translates. -/
theorem allocateWith_lawRefines (restSafe : Safe rest Measure.Set.univ)
    (memSafe : Safe (Code.memRec keyed order rank body) Measure.Set.univ)
    {code : Code (fetchBase base key result) .prob (.product result (Store key result))}
    (supplies : Supplies keyed order rank body code) (outSafe : Safe out Measure.Set.univ)
    (restAt : TranslatesAt (Typed.Called.reader (.head : Var (Outer key result :: base) (Outer key result)))
      (Hole.here : Hole (carried key result) (Outer key result :: base)
        (.arrow key result :: Outer key result :: base) (Outer key result :: base))
      .reads (Latent.fill .pure ty) (Latent.passing_fill_pure _ ty) (rest.rename restWeakening) out) :
    Rewrite.LawRefines (Phrase.bind (Code.memRec keyed order rank body) rest)
      (Phrase.bind (Code.ret (.lam (.thunk (certifiedFetch code supplies.safe)))) (project out)) := by
  obtain ⟨realize, world, empty, probability, admits⟩ := supplies.admitted
  have reads : Typed.Reads (outerAt realize world)
      (Typed.Called.reader (.head : Var (Outer key result :: base) (Outer key result))) :=
    Typed.Called.reads _ _ _
  have renamedSafe := Safe.rename rest restWeakening restSafe
  exact allocation_lawRefines keyed order rank (realize := realize) (world := world) restSafe renamedSafe
    (fun table fetch input => Safe.Meaning.rename_at rest restSafe restWeakening renamedSafe _ _ fun boundVar => by
      cases boundVar <;> rfl)
    outSafe memSafe (empty memSafe) probability
    (Typed.code_fundamental (outerAt realize world) reads probability restAt)
    (Safe.lam (Safe.thunk supplies.safe)) admits

include rankSafe in
/-- The ranked fetch of the body's own step is supplied: its model is the
residual of the store's clamp. -/
theorem Supplies.ofSteps (steps : Steps keyed output order rank bodySafe step) (pure : Pure rank) :
    Supplies keyed order rank body (.rankFix order (fetchRank rank) (.var .head) (fetchStep keyed step)) :=
  ⟨rankFix_safe keyed order rank rankSafe steps.1,
    fun input => tableLaw keyed output order rank bodySafe input.2, fun _ => storeWorld,
    fun memSafe input => by
      show Space.Monad.Laws.embed .prob _ (residualAt keyed output order rank bodySafe input.2
        (FirstOrder.List.encode (element := .product key result) [])) = _
      rw [residualAt_empty keyed output order rank bodySafe memSafe input.2],
    fun _ _ => SFinite.ofProbability_probability _,
    outerAdmits keyed output order rank rankSafe bodySafe steps pure⟩

include rankSafe output bodySafe in
/-- ALLOCATE, from syntax: the rest beneath the fetch and the body read through
it translate, and the step is the swapped translation of the body. -/
theorem allocateRec_lawRefines (pure : Pure rank) (restSafe : Safe rest Measure.Set.univ)
    (memSafe : Safe (Code.memRec keyed order rank body) Measure.Set.univ)
    {translated : Code (Store key result :: bodyBase (fetchBase base key result) key result) .prob
      (.product result (Store key result))}
    (translatedSafe : Safe translated Measure.Set.univ)
    (bodyAt : TranslatesAt (Typed.Called.reader (.tail .head :
        Var (bodyBase (fetchBase base key result) key result) (Fetch key result)))
      (Hole.here : Hole (bodyCarried key result) (bodyBase (fetchBase base key result) key result)
        (Masked key result :: bodyBase (fetchBase base key result) key result)
        (bodyBase (fetchBase base key result) key result))
      .reads (Latent.fill .pure result) (Latent.passing_fill_pure _ result) (body.rename bodyRenaming) translated)
    (sharpens : Sharpens missSwap translated step)
    (outSafe : Safe out Measure.Set.univ)
    (restAt : TranslatesAt (Typed.Called.reader (.head : Var (Outer key result :: base) (Outer key result)))
      (Hole.here : Hole (carried key result) (Outer key result :: base)
        (.arrow key result :: Outer key result :: base) (Outer key result :: base))
      .reads (Latent.fill .pure ty) (Latent.passing_fill_pure _ ty) (rest.rename restWeakening) out) :
    Rewrite.LawRefines (Phrase.bind (Code.memRec keyed order rank body) rest)
      (Phrase.bind
        (Code.ret (.lam (.thunk
          (certifiedFetch (.rankFix order (fetchRank rank) (.var .head) (fetchStep keyed step))
            (fetch_safe_of keyed order rank rankSafe translatedSafe sharpens)))))
        (project out)) := by
  have steps := steps_of keyed output order rank bodySafe translatedSafe bodyAt sharpens
  exact allocateWith_lawRefines keyed order rank restSafe memSafe
    (Supplies.ofSteps keyed output order rank rankSafe bodySafe steps pure) outSafe restAt

end Allocation

end RePPL.Ch.Meaning.Memo.Recursive
