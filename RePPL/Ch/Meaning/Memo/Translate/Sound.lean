module

public import RePPL.Ch.Meaning.Memo.Translate
public import RePPL.Ch.Meaning.Memo.Cache
public import RePPL.Ch.Meaning.Fold.Rule
public import RePPL.Ch.Meaning.Fix.StateLoop
public import RePPL.Ch.Meaning.Safe.Equations
public import RePPL.Ch.Meaning.Safe.Promote
public import RePPL.Ch.Meaning.Rewrite
public import RePPL.Ch.Meaning.Simulate
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Meaning.Space.Renaming
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# What the store-passing combinators mean

The spaces a table and a store live in, the law of the table a body draws
(`tableLaw`), how a store and a table realize one another (`realize`), and the
safety and meaning of each combinator a translation is built from: `keep`,
`seq`, `readCode`, `project`, and the steps of a fold and a state loop.

The read is the one place the store matters. On a hit the overlay holds the
stored value. On a miss the store-passing code draws the body at the key and
appends it (`read_kernel`, `read_appends`).

`Typed.fundamental` composes these into the soundness of the typed
certificate; `foldM_family_values` and `stateFix_family_values` are its
iteration cases.
-/
namespace RePPL.Ch.Meaning.Memo.Translate.Sound

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Syntax.Binding FirstOrder.MemoCache

attribute [local instance low] Classical.propDecidable

variable {carried : Carried} {storeTy : Ty} {Material : Space.{0, 0} SFinite.realSource} {keyTy result : Ty}
  (keyed : Key keyTy) {base : Ctx}

/-! ### Spaces -/

/-- The table's space. -/
noncomputable abbrev TableSpace (carried : Carried) : Space SFinite.realSource := Space.Types.space carried.table

/-- The store's space. -/
noncomputable abbrev StoreSpace (store : Ty) : Space SFinite.realSource := Space.Types.space store

/-- The entries a store holds. -/
noncomputable def entries (store : (StoreSpace (Store keyTy result)).Carrier) : FirstOrder.MemoCache.KeyedCache keyTy result :=
  FirstOrder.List.decode (element := .product keyTy result) store

/-- A table read through a store, jointly varying. -/
noncomputable def overlaid {domain : Space SFinite.realSource}
    (store : Hom domain (StoreSpace (Store keyTy result))) (table : Hom domain (TableSpace (Carried.memo keyTy result))) :
    Hom domain (TableSpace (Carried.memo keyTy result)) :=
  Cache.Keyed.overlayHom keyed store table

theorem overlaid_apply {domain : Space SFinite.realSource}
    (store : Hom domain (StoreSpace (Store keyTy result))) (table : Hom domain (TableSpace (Carried.memo keyTy result)))
    (point : domain.Carrier) :
    overlaid keyed store table point = Cache.Keyed.overlay keyed (entries (store point)) (table point) := by
  show Safe.Meaning.meaning (Keyed.overlayCode keyed result) (Cache.Keyed.overlayCode_safe keyed result)
      (table point, (store point, ())) = _
  unfold Cache.Keyed.overlay entries
  rw [FirstOrder.List.encode_decode]

/-! ### Where the table sits -/

/-- The base environment the table's body reads, from the target's. -/
noncomputable def lowered {source target : Ctx} (hole : Hole carried base source target) :
    Hom (Space.Types.environment target) (Space.Types.environment base) :=
  Space.Renaming.renameEnvironment hole.lower

/-! ### The table's law and the observation -/

section Law

variable (firstOrder : Syntax.FirstOrder result) (body : Code (keyTy :: base) .prob result)
  (bodySafe : Safe body Measure.Set.univ)

/-- The table drawn at a base environment, as an s-finite law. -/
noncomputable def tableLaw :
    Hom (Space.Types.environment base) (SFinite.object (TableSpace (Carried.memo keyTy result))) :=
  Hom.comp (Space.Monad.Laws.embed .prob (TableSpace (Carried.memo keyTy result)))
    (Safe.Meaning.meaning (Code.mem keyed body) (Safe.mem_firstOrder keyed bodySafe firstOrder))

/-- After a run that leaves a value and a store: draw the table and observe the
value beside the table read through the store. -/
noncomputable def observe {ty : Ty} {codomain : Space SFinite.realSource}
    (law : SFinite.Law (TableSpace (Carried.memo keyTy result)))
    (kernel : Hom (Space.product (Space.Types.space ty) (TableSpace (Carried.memo keyTy result)))
      (SFinite.object codomain)) :
    Hom (Space.Types.space (.product ty (Store keyTy result))) (SFinite.object codomain) :=
  SFinite.bindContext (Hom.constant _ _ law)
    (Hom.comp kernel
      (Space.pair (Hom.comp (Space.first _ _) (Space.first _ _))
        (overlaid keyed (Hom.comp (Space.second _ _) (Space.first _ _)) (Space.second _ _))))

theorem observe_apply {ty : Ty} {codomain : Space SFinite.realSource}
    (law : SFinite.Law (TableSpace (Carried.memo keyTy result)))
    (kernel : Hom (Space.product (Space.Types.space ty) (TableSpace (Carried.memo keyTy result)))
      (SFinite.object codomain))
    (value : (Space.Types.space ty).Carrier) (store : (StoreSpace (Store keyTy result)).Carrier) :
    observe keyed law kernel (value, store) =
      SFinite.bind law
        (Hom.comp kernel
          (Space.pair (Hom.constant _ _ value)
            (overlaid keyed (Hom.constant _ _ store) (Hom.identity _)))) :=
  SFinite.bindContext_apply _ _ _

noncomputable def overlayLaw (law : SFinite.Law (TableSpace (Carried.memo keyTy result))) :
    Hom (StoreSpace (Store keyTy result)) (SFinite.object (TableSpace (Carried.memo keyTy result))) :=
  SFinite.bindContext (Hom.constant _ _ law)
    (Hom.comp (SFinite.unit _) (overlaid keyed (Space.first _ _) (Space.second _ _)))

theorem overlayLaw_apply (law : SFinite.Law (TableSpace (Carried.memo keyTy result)))
    (store : (StoreSpace (Store keyTy result)).Carrier) :
    overlayLaw keyed law store =
      SFinite.bind law (Hom.comp (SFinite.unit _) (overlaid keyed (Hom.constant _ _ store) (Hom.identity _))) :=
  SFinite.bindContext_apply _ _ _

theorem observe_overlay {ty : Ty} {codomain : Space SFinite.realSource}
    (law : SFinite.Law (TableSpace (Carried.memo keyTy result)))
    (kernel : Hom (Space.product (Space.Types.space ty) (TableSpace (Carried.memo keyTy result)))
      (SFinite.object codomain))
    (value : (Space.Types.space ty).Carrier) (store : (StoreSpace (Store keyTy result)).Carrier) :
    SFinite.bind (overlayLaw keyed law store)
        (Hom.comp kernel (Space.pair (Hom.constant _ _ value) (Hom.identity _))) =
      observe keyed law kernel (value, store) := by
  rw [overlayLaw_apply, observe_apply, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun table => ?_
  exact SFinite.pure_bind _ _

end Law

/-! ### A code that reads no table -/

section Keep

variable {target : Ctx}

theorem keep_safe {grade : Grade} {ty : Ty} {code : Code target grade ty}
    (codeSafe : Safe code Measure.Set.univ) :
    Safe (keep (store := storeTy) code) Measure.Set.univ := by
  cases grade
  · exact Safe.bind (Safe.rename _ _ codeSafe) (Safe.ret (Safe.pair (Safe.var _) (Safe.var _)))
  · exact Safe.bind (Safe.rename _ _ codeSafe)
      (Safe.lift (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))))

/-- A kept code runs the code and returns its value beside the store. -/
theorem keep_embed {grade : Grade} {ty : Ty} (code : Code target grade ty)
    (codeSafe : Safe code Measure.Set.univ) (safe : Safe (keep (store := storeTy) code) Measure.Set.univ)
    (store : (StoreSpace storeTy).Carrier) (input : (Space.Types.environment target).Carrier) :
    Space.Monad.Laws.embed grade (Space.Types.space (.product ty storeTy))
        (Safe.Meaning.meaning (keep code) safe (store, input)) =
      SFinite.bind (Space.Monad.Laws.embed grade (Space.Types.space ty)
          (Safe.Meaning.meaning code codeSafe input))
        (Hom.comp (SFinite.unit _) (Space.pair (Hom.identity _) (Hom.constant _ _ store))) := by
  have weakSafe : Safe (code.weaken storeTy) Measure.Set.univ := Safe.rename _ _ codeSafe
  cases grade
  · have retSafe : Safe (.ret (.pair (.var .head) (.var (.tail .head))) :
        Code (ty :: storeTy :: target) .prob (.product ty storeTy)) Measure.Set.univ :=
      Safe.ret (Safe.pair (Safe.var _) (Safe.var _))
    refine (Safe.Meaning.bind_embed_everywhere _ _ safe weakSafe retSafe (store, input)).trans ?_
    rw [Safe.Meaning.weaken code codeSafe weakSafe store input]
    refine SFinite.bind_congr rfl fun value => ?_
    have returned : Safe.Meaning.meaning _ retSafe (value, (store, input)) =
        Space.Monad.Laws.unit .prob (Space.Types.space (.product ty storeTy)) (value, store) := by
      rw [Safe.Meaning.meaning_apply]
      refine (Safe.ret_apply (.pair (.var .head) (.var (.tail .head))) retSafe _).trans ?_
      rw [← Safe.Meaning.meaning_apply, Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _),
        Safe.Values.var_apply, Safe.Values.var_apply]
      rfl
    change Space.Monad.Laws.embed .prob (Space.Types.space (.product ty storeTy))
        (Safe.Meaning.meaning _ retSafe (value, (store, input))) =
      SFinite.unit (Space.product (Space.Types.space ty) (StoreSpace storeTy)) (value, store)
    rw [returned, Space.Laws.embed_unit]
    rfl
  · have retSafe : Safe (.lift (.ret (.pair (.var .head) (.var (.tail .head)))) :
        Code (ty :: storeTy :: target) .sfin (.product ty storeTy)) Measure.Set.univ :=
      Safe.lift (Safe.ret (Safe.pair (Safe.var _) (Safe.var _)))
    refine (Safe.Meaning.bind_embed_everywhere _ _ safe weakSafe retSafe (store, input)).trans ?_
    rw [Safe.Meaning.weaken code codeSafe weakSafe store input]
    refine SFinite.bind_congr rfl fun value => ?_
    change Safe.Meaning.meaning _ retSafe (value, (store, input)) =
      SFinite.unit (Space.product (Space.Types.space ty) (StoreSpace storeTy)) (value, store)
    rw [Safe.Meaning.lift_ret_at _ retSafe, Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _),
      Safe.Values.var_apply, Safe.Values.var_apply]
    rfl

end Keep

/-! ### Sequencing -/

theorem lowered_there {source target : Ctx} (hole : Hole carried base source target) (bound : Ty)
    (value : (Space.Types.space bound).Carrier) (input : (Space.Types.environment target).Carrier) :
    lowered (Hole.there bound hole) (value, input) = lowered hole input :=
  Safe.Substitution.environment_ext _ _ fun boundVar =>
    (Space.Traversal.lookup_assemble _ boundVar _).trans
      (Space.Traversal.lookup_assemble (fun {_} boundVar => Space.Types.lookup (hole.lower boundVar))
        boundVar input).symm

theorem lowered_rankAgain {source target : Ctx} (hole : Hole carried base source target)
    (state answer : Ty)
    (value : (Space.Types.space (RankAgainCarried carried.store state answer)).Carrier)
    (input : (Space.Types.environment target).Carrier) :
    lowered (Hole.rankAgain state answer hole) (value, input) = lowered hole input :=
  Safe.Substitution.environment_ext _ _ fun boundVar =>
    (Space.Traversal.lookup_assemble _ boundVar _).trans
      (Space.Traversal.lookup_assemble (fun {_} boundVar => Space.Types.lookup (hole.lower boundVar))
        boundVar input).symm

section Seq

variable {target : Ctx}

theorem unpair_safe {bound : Ty} :
    ∀ {ty : Ty} (boundVar : Var (storeTy :: bound :: target) ty),
      Safe (unpair (store := storeTy) (target := target) (bound := bound) boundVar)
        Measure.Set.univ
  | _, .head => Safe.projectSecond (Safe.var _)
  | _, .tail .head => Safe.projectFirst (Safe.var _)
  | _, .tail (.tail _) => Safe.var _

theorem unpair_at {bound : Ty} (value : (Space.Types.space bound).Carrier)
    (after : (StoreSpace storeTy).Carrier) (store : (StoreSpace storeTy).Carrier)
    (input : (Space.Types.environment target).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (storeTy :: bound :: target) ty),
      Safe.Meaning.meaning (unpair (store := storeTy) (target := target) (bound := bound) boundVar)
          (unpair_safe boundVar) ((value, after), (store, input)) =
        Space.Types.lookup boundVar (after, (value, input))
  | _, .head => by
      refine (Safe.Rules.projectSecond_apply (.var .head) (Safe.projectSecond (Safe.var _))
        (Safe.var _) _).trans ?_
      rw [Safe.Values.var_apply]
      rfl
  | _, .tail .head => by
      refine (Safe.Rules.projectFirst_apply (.var .head) (Safe.projectFirst (Safe.var _))
        (Safe.var _) _).trans ?_
      rw [Safe.Values.var_apply]
      rfl
  | _, .tail (.tail boundVar) => Safe.Values.var_apply (.tail (.tail boundVar)) _ _

theorem seq_safe {bound ty : Ty} {left right : Grade}
    {first : Code (storeTy :: target) left (.product bound storeTy)}
    {next : Code (storeTy :: bound :: target) right (.product ty storeTy)}
    (firstSafe : Safe first Measure.Set.univ) (nextSafe : Safe next Measure.Set.univ) :
    Safe (seq first next) Measure.Set.univ :=
  Safe.bind firstSafe (Safe.subst next _ unpair_safe nextSafe)

/-- A sequence runs its first step, then the next from the value and store the
step leaves. -/
theorem seq_embed {bound ty : Ty} {left right : Grade}
    (first : Code (storeTy :: target) left (.product bound storeTy))
    (next : Code (storeTy :: bound :: target) right (.product ty storeTy))
    (firstSafe : Safe first Measure.Set.univ) (nextSafe : Safe next Measure.Set.univ)
    (safe : Safe (seq first next) Measure.Set.univ) (store : (StoreSpace storeTy).Carrier)
    (input : (Space.Types.environment target).Carrier) {codomain : Space.{0, 0} SFinite.realSource}
    (after : Hom (Space.Types.space (.product ty storeTy)) (SFinite.object codomain)) :
    SFinite.bind
        (Space.Monad.Laws.embed (Grade.join left right) (Space.Types.space (.product ty storeTy))
          (Safe.Meaning.meaning (seq first next) safe (store, input)))
        after =
      SFinite.bind
        (Space.Monad.Laws.embed left (Space.Types.space (.product bound storeTy))
          (Safe.Meaning.meaning first firstSafe (store, input)))
        (SFinite.bindContext
          (Hom.comp (Space.Monad.Laws.embed right (Space.Types.space (.product ty storeTy)))
            (Hom.comp (Safe.Meaning.meaning next nextSafe)
              (Space.pair (Space.second _ _)
                (Space.pair (Space.first _ _) (Hom.constant _ _ input)))))
          (Hom.comp after (Space.second _ _))) := by
  have substSafe : Safe (next.subst unpair) Measure.Set.univ := Safe.subst next _ unpair_safe nextSafe
  refine (congrArg (fun law => SFinite.bind law after)
    (Safe.Meaning.bind_embed_everywhere first (next.subst unpair) safe firstSafe substSafe
      (store, input))).trans ?_
  rw [SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun point => ?_
  rw [SFinite.bindContext_apply]
  show SFinite.bind (Space.Monad.Laws.embed right (Space.Types.space (.product ty storeTy))
      (Safe.Meaning.meaning (next.subst unpair) substSafe (point, (store, input)))) after = _
  rw [Safe.Meaning.subst_at next nextSafe unpair unpair_safe substSafe (point, (store, input))
    (point.2, (point.1, input)) (unpair_at point.1 point.2 store input)]
  rfl

end Seq

section Square

variable (firstOrder : Syntax.FirstOrder result) (body : Code (keyTy :: base) .prob result)
  (bodySafe : Safe body Measure.Set.univ)

/-- A store at one input, realized as the table it stands for: its entries
overlaid on a fresh draw of the table. -/
noncomputable def realize {source target : Ctx} (hole : Hole (Carried.memo keyTy result) base source target)
    (input : (Space.Types.environment target).Carrier) :
    Hom (StoreSpace (Store keyTy result)) (SFinite.object (TableSpace (Carried.memo keyTy result))) :=
  overlayLaw keyed (tableLaw keyed firstOrder body bodySafe (lowered hole input))

theorem realize_apply {source target : Ctx} (hole : Hole (Carried.memo keyTy result) base source target)
    (input : (Space.Types.environment target).Carrier) (store : (StoreSpace (Store keyTy result)).Carrier) :
    realize keyed firstOrder body bodySafe hole input store =
      SFinite.bind (tableLaw keyed firstOrder body bodySafe (lowered hole input))
        (Hom.comp (SFinite.unit _) (overlaid keyed (Hom.constant _ _ store) (Hom.identity _))) :=
  overlayLaw_apply keyed _ store

end Square

/-- A translated code at one input, run from a store. -/
noncomputable def targetAt {target : Ctx} {grade : Grade} {ty : Ty}
    (translated : Code (storeTy :: target) grade (.product ty storeTy))
    (translatedSafe : Safe translated Measure.Set.univ)
    (input : (Space.Types.environment target).Carrier) :
    Hom (StoreSpace storeTy)
      (SFinite.object (Space.product (Space.Types.space ty) (StoreSpace storeTy))) :=
  Hom.comp (Space.Monad.Laws.embed grade (Space.Types.space (.product ty storeTy)))
    (Hom.comp (Safe.Meaning.meaning translated translatedSafe)
      (Space.pair (Hom.identity _) (Hom.constant _ _ input)))

def storeWorld : Simulate.World (StoreSpace (Store keyTy result)) where
  le earlier later := FirstOrder.MemoCache.Keyed.cacheExtends
    (entries earlier) (entries later)
  refl _ := FirstOrder.MemoCache.Keyed.cacheExtends_refl _
  trans := FirstOrder.MemoCache.Keyed.cacheExtends_trans

/-! ### The read -/

section ReadCode

variable {target : Ctx}

theorem sumCases_safe {context : Ctx} {left right ty : Ty} {grade : Grade}
    {scrutinee : Val context (.sum left right)} {first : Code (left :: context) grade ty}
    {second : Code (right :: context) grade ty} (scrutineeSafe : Safe scrutinee Measure.Set.univ)
    (firstSafe : Safe first Measure.Set.univ) (secondSafe : Safe second Measure.Set.univ) :
    Safe (Phrase.sumCases scrutinee first second) Measure.Set.univ :=
  Safe.sumCases scrutineeSafe (Safe.safe_restrict first (fun _ _ => trivial) firstSafe)
    (Safe.safe_restrict second (fun _ _ => trivial) secondSafe)

theorem ret_embed {context : Ctx} {ty : Ty} (value : Val context ty)
    (safe : Safe (Code.ret value) Measure.Set.univ) (valueSafe : Safe value Measure.Set.univ)
    (point : (Space.Types.environment context).Carrier) :
    Space.Monad.Laws.embed .prob (Space.Types.space ty) (Safe.Meaning.meaning (Code.ret value) safe point) =
      SFinite.pure _ (Safe.Meaning.meaning value valueSafe point) := by
  rw [Safe.Rules.ret_everywhere_of value safe valueSafe point, Space.Laws.embed_unit]

theorem heldCode_safe {key : Val target keyTy} (keySafe : Safe key Measure.Set.univ) :
    Safe (heldCode keyed (result := result) key) Measure.Set.univ :=
  Cache.Keyed.lookupAt_safe keyed (Safe.rename _ _ keySafe) (Safe.var _)

theorem hitCode_safe : Safe (hitCode (keyTy := keyTy) (result := result) (target := target)) Measure.Set.univ :=
  Safe.ret (Safe.pair (Safe.var _) (Safe.var _))

theorem drawSubst_safe {source : Ctx} (hole : Hole (Carried.memo keyTy result) base source target) {key : Val target keyTy}
    (keySafe : Safe key Measure.Set.univ) :
    ∀ {ty : Ty} (boundVar : Var (keyTy :: base) ty),
      Safe (drawSubst hole key boundVar) Measure.Set.univ
  | _, .head => Safe.rename _ _ (Safe.rename _ _ keySafe)
  | _, .tail _ => Safe.var _

theorem drawnKey_safe {key : Val target keyTy} (keySafe : Safe key Measure.Set.univ) :
    Safe (key.rename (Renaming.skip result (Renaming.skip .unit (Renaming.weaken (Store keyTy result))))) Measure.Set.univ :=
  Safe.rename _ _ keySafe

theorem extendedCode_safe {key : Val target keyTy} (keySafe : Safe key Measure.Set.univ)
    (insertion : Insertion := .append) :
    Safe (extendedCode (result := result) key insertion) Measure.Set.univ := by
  have entry := Safe.pair (drawnKey_safe (result := result) keySafe) (Safe.var .head)
  cases insertion
  · exact Cache.appendAt_safe (Safe.var _) entry
  · exact Safe.listCons entry (Safe.var _)

theorem missCode_safe {source : Ctx} {hole : Hole (Carried.memo keyTy result) base source target}
    {body : Code (keyTy :: base) .prob result} (bodySafe : Safe body Measure.Set.univ)
    {key : Val target keyTy} (keySafe : Safe key Measure.Set.univ)
    (insertion : Insertion := .append) :
    Safe (missCode hole body key insertion) Measure.Set.univ :=
  Safe.bind (Safe.subst body _ (drawSubst_safe hole keySafe) bodySafe)
    (Safe.ret (Safe.pair (Safe.var _) (extendedCode_safe keySafe insertion)))

theorem readCodeWith_safe {source : Ctx} {hole : Hole (Carried.memo keyTy result) base source target}
    {body : Code (keyTy :: base) .prob result} (bodySafe : Safe body Measure.Set.univ)
    {key : Val target keyTy} (keySafe : Safe key Measure.Set.univ)
    (insertion : Insertion) :
    Safe (readCodeWith keyed body insertion hole key) Measure.Set.univ :=
  sumCases_safe (heldCode_safe keyed keySafe) hitCode_safe (missCode_safe bodySafe keySafe insertion)

theorem readCode_safe {source : Ctx} {hole : Hole (Carried.memo keyTy result) base source target}
    {body : Code (keyTy :: base) .prob result} (bodySafe : Safe body Measure.Set.univ)
    {key : Val target keyTy} (keySafe : Safe key Measure.Set.univ) :
    Safe (readCode keyed hole body key) Measure.Set.univ :=
  readCodeWith_safe keyed bodySafe keySafe .append

theorem heldCode_at {key : Val target keyTy} (keySafe : Safe key Measure.Set.univ)
    (safe : Safe (heldCode keyed (result := result) key) Measure.Set.univ)
    (store : (StoreSpace (Store keyTy result)).Carrier) (input : (Space.Types.environment target).Carrier) :
    Safe.Meaning.meaning (heldCode keyed key) safe (store, input) =
      FirstOrder.MemoCache.Keyed.cacheRead (entries store) (Safe.Meaning.meaning key keySafe input) := by
  refine (Cache.Keyed.lookupAt_apply keyed _ _ safe (Safe.rename _ _ keySafe) (Safe.var _) (store, input)).trans ?_
  rw [Safe.Values.var_apply, Safe.Meaning.weaken key keySafe]
  rfl

theorem hitCode_embed (held : (Space.Types.space result).Carrier) (store : (StoreSpace (Store keyTy result)).Carrier)
    (input : (Space.Types.environment target).Carrier) :
    Space.Monad.Laws.embed .prob (Space.Types.space (.product result (Store keyTy result)))
        (Safe.Meaning.meaning hitCode hitCode_safe (held, (store, input))) =
      SFinite.pure _ (held, store) := by
  refine (ret_embed _ hitCode_safe (Safe.pair (Safe.var _) (Safe.var _)) _).trans ?_
  rw [Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _), Safe.Values.var_apply,
    Safe.Values.var_apply]
  rfl

theorem drawSubst_at {source : Ctx} (hole : Hole (Carried.memo keyTy result) base source target) {key : Val target keyTy}
    (keySafe : Safe key Measure.Set.univ) (empty : (Space.Types.space .unit).Carrier)
    (store : (StoreSpace (Store keyTy result)).Carrier) (input : (Space.Types.environment target).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (keyTy :: base) ty),
      Safe.Meaning.meaning (drawSubst hole key boundVar) (drawSubst_safe hole keySafe boundVar)
          (empty, (store, input)) =
        Space.Types.lookup boundVar (Safe.Meaning.meaning key keySafe input, lowered hole input)
  | _, .head =>
      (Safe.Meaning.weaken (key.weaken (Store keyTy result)) (Safe.rename _ _ keySafe) _ empty
        (store, input)).trans
        (Safe.Meaning.weaken key keySafe _ store input)
  | _, .tail boundVar =>
      (Safe.Values.var_apply _ _ _).trans
        (Space.Traversal.lookup_assemble (fun {_} boundVar => Space.Types.lookup (hole.lower boundVar))
          boundVar input).symm

theorem drawnKey_at {key : Val target keyTy} (keySafe : Safe key Measure.Set.univ)
    (value : (Space.Types.space result).Carrier) (empty : (Space.Types.space .unit).Carrier)
    (store : (StoreSpace (Store keyTy result)).Carrier) (input : (Space.Types.environment target).Carrier) :
    Safe.Meaning.meaning (key.rename (Renaming.skip result (Renaming.skip .unit (Renaming.weaken (Store keyTy result)))))
      (drawnKey_safe keySafe) (value, empty, store, input) = Safe.Meaning.meaning key keySafe input := by
  exact Safe.Meaning.rename_at key keySafe _ (drawnKey_safe keySafe) (value, empty, store, input) input
    fun _ => rfl

theorem extendedCode_at {key : Val target keyTy} (keySafe : Safe key Measure.Set.univ)
    (value : (Space.Types.space result).Carrier) (empty : (Space.Types.space .unit).Carrier)
    (store : (StoreSpace (Store keyTy result)).Carrier) (input : (Space.Types.environment target).Carrier) :
    Safe.Meaning.meaning (extendedCode key) (extendedCode_safe keySafe) (value, (empty, (store, input))) =
      Cache.Keyed.appendHom (entries store) (Safe.Meaning.meaning key keySafe input) value := by
  refine (Safe.Values.appendAt_apply _ _ (extendedCode_safe keySafe) (Safe.var _)
    (Safe.pair (drawnKey_safe keySafe) (Safe.var _)) _).trans ?_
  rw [Cache.Keyed.appendHom_apply, Safe.Rules.pair_apply _ _ _ (drawnKey_safe keySafe) (Safe.var _),
    Safe.Values.var_apply, Safe.Values.var_apply,
    drawnKey_at keySafe value empty store input]
  rfl

noncomputable def extend {key : Val target keyTy} (keySafe : Safe key Measure.Set.univ)
    (empty : (Space.Types.space .unit).Carrier) (store : (StoreSpace (Store keyTy result)).Carrier)
    (input : (Space.Types.environment target).Carrier) (insertion : Insertion) :
    Hom (Space.Types.space result) (StoreSpace (Store keyTy result)) :=
  Hom.comp (Safe.Meaning.meaning (extendedCode key insertion) (extendedCode_safe keySafe insertion))
    (Space.pair (Hom.identity _) (Hom.constant _ _ (empty, store, input)))

theorem entries_appendHom (cache : FirstOrder.MemoCache.KeyedCache keyTy result) (key : (Space.Types.space keyTy).Carrier)
    (value : (Space.Types.space result).Carrier) :
    entries (Cache.Keyed.appendHom cache key value) = cache ++ [(key, value)] := by
  unfold entries
  rw [Cache.Keyed.appendHom_apply, FirstOrder.List.decode_encode]

theorem extend_read {key : Val target keyTy} (keySafe : Safe key Measure.Set.univ)
    (empty : (Space.Types.space .unit).Carrier) (store : (StoreSpace (Store keyTy result)).Carrier)
    (input : (Space.Types.environment target).Carrier) (insertion : Insertion)
    (miss : Keyed.cacheRead (entries store) (Safe.Meaning.meaning key keySafe input) = .inr ())
    (value : (Space.Types.space result).Carrier) (other : (Space.Types.space keyTy).Carrier) :
    Keyed.cacheRead (entries (extend keySafe empty store input insertion value)) other =
      Keyed.cacheRead (entries store ++ [(Safe.Meaning.meaning key keySafe input, value)]) other := by
  change Keyed.cacheRead (entries (Safe.Meaning.meaning (extendedCode key insertion)
    (extendedCode_safe keySafe insertion) (value, empty, store, input))) other = _
  cases insertion
  · rw [extendedCode_at, entries_appendHom]
  · erw [Safe.Rules.listCons_apply _ _ (extendedCode_safe (result := result) keySafe .prepend)
          (Safe.pair (drawnKey_safe keySafe) (Safe.var _)) (Safe.var _),
        Safe.Rules.pair_apply _ _ _ (drawnKey_safe keySafe) (Safe.var _),
        Safe.Values.var_apply, Safe.Values.var_apply,
        drawnKey_at keySafe value empty store input]
    unfold entries
    rw [FirstOrder.List.decode_encode]
    exact Keyed.cacheRead_cons_of_miss miss value other

theorem missCode_embed {source : Ctx} (hole : Hole (Carried.memo keyTy result) base source target)
    {body : Code (keyTy :: base) .prob result} (bodySafe : Safe body Measure.Set.univ)
    {key : Val target keyTy} (keySafe : Safe key Measure.Set.univ)
    (empty : (Space.Types.space .unit).Carrier) (store : (StoreSpace (Store keyTy result)).Carrier)
    (input : (Space.Types.environment target).Carrier)
    (insertion : Insertion := .append) :
    Space.Monad.Laws.embed .prob (Space.Types.space (.product result (Store keyTy result)))
        (Safe.Meaning.meaning (missCode hole body key insertion) (missCode_safe bodySafe keySafe insertion)
          (empty, (store, input))) =
      SFinite.bind
        (Space.Monad.Laws.embed .prob (Space.Types.space result)
          (Safe.Meaning.meaning body bodySafe (Safe.Meaning.meaning key keySafe input, lowered hole input)))
        (Hom.comp (SFinite.unit _)
          (Space.pair (Hom.identity _)
            (extend keySafe empty store input insertion))) := by
  have drawnSafe : Safe (body.subst (drawSubst hole key)) Measure.Set.univ :=
    Safe.subst body _ (drawSubst_safe hole keySafe) bodySafe
  have returnSafe : Safe (Code.ret (.pair (.var .head) (extendedCode key insertion)) :
      Code (result :: .unit :: Store keyTy result :: target) .prob (.product result (Store keyTy result)))
      Measure.Set.univ :=
    Safe.ret (Safe.pair (Safe.var _) (extendedCode_safe keySafe insertion))
  refine (Safe.Meaning.bind_embed_everywhere _ _ (missCode_safe bodySafe keySafe insertion) drawnSafe returnSafe
    (empty, (store, input))).trans ?_
  rw [Safe.Meaning.subst_at body bodySafe (drawSubst hole key) (drawSubst_safe hole keySafe) drawnSafe
    (empty, (store, input)) (Safe.Meaning.meaning key keySafe input, lowered hole input)
    (drawSubst_at hole keySafe empty store input)]
  refine SFinite.bind_congr rfl fun value => ?_
  show Space.Monad.Laws.embed .prob (Space.Types.space (.product result (Store keyTy result)))
    (Safe.Meaning.meaning _ returnSafe (value, (empty, (store, input)))) = _
  refine (ret_embed _ returnSafe (Safe.pair (Safe.var _) (extendedCode_safe keySafe insertion)) _).trans ?_
  rw [Safe.Rules.pair_apply _ _ _ (Safe.var _) (extendedCode_safe keySafe insertion), Safe.Values.var_apply]
  rfl

theorem readCode_at {source : Ctx} (hole : Hole (Carried.memo keyTy result) base source target)
    {body : Code (keyTy :: base) .prob result} (bodySafe : Safe body Measure.Set.univ)
    {key : Val target keyTy} (keySafe : Safe key Measure.Set.univ)
    (store : (StoreSpace (Store keyTy result)).Carrier) (input : (Space.Types.environment target).Carrier)
    (insertion : Insertion := .append) :
    Safe.Meaning.meaning (readCodeWith keyed body insertion hole key) (readCodeWith_safe keyed bodySafe keySafe insertion) (store, input) =
      match FirstOrder.MemoCache.Keyed.cacheRead (entries store) (Safe.Meaning.meaning key keySafe input) with
      | .inl held => Safe.Meaning.meaning hitCode hitCode_safe (held, (store, input))
      | .inr empty =>
          Safe.Meaning.meaning (missCode hole body key insertion) (missCode_safe bodySafe keySafe insertion)
            (empty, (store, input)) := by
  refine (Safe.Meaning.sumCases_everywhere (heldCode keyed key) hitCode (missCode hole body key insertion)
    (readCodeWith_safe keyed bodySafe keySafe insertion) (heldCode_safe keyed keySafe) hitCode_safe
    (missCode_safe bodySafe keySafe insertion) (store, input)).trans ?_
  rw [Space.Operations.sumCases_apply, heldCode_at keyed keySafe]
  cases FirstOrder.MemoCache.Keyed.cacheRead (entries store) (Safe.Meaning.meaning key keySafe input) <;> rfl

end ReadCode

section Read

variable (firstOrder : Syntax.FirstOrder result) (body : Code (keyTy :: base) .prob result)
  (bodySafe : Safe body Measure.Set.univ)

theorem tableLaw_apply (point : (Space.Types.environment base).Carrier) :
    tableLaw keyed firstOrder body bodySafe point =
      Space.Monad.Laws.embed .prob (TableSpace (Carried.memo keyTy result))
        (Space.Countable.memValue keyed firstOrder (Safe.Meaning.meaning body bodySafe) point) := by
  show Space.Monad.Laws.embed .prob (TableSpace (Carried.memo keyTy result))
    (Safe.Meaning.meaning (Code.mem keyed body) (Safe.mem_firstOrder keyed bodySafe firstOrder) point) = _
  rw [Safe.Values.mem_firstOrder]

/-- After a miss: the value beside the table read through the store with the
value appended at the key. -/
noncomputable def missKernel {codomain : Space SFinite.realSource} (store : (StoreSpace (Store keyTy result)).Carrier)
    (key : (Space.Types.space keyTy).Carrier)
    (kernel : Hom (Space.product (Space.Types.space result) (TableSpace (Carried.memo keyTy result)))
      (SFinite.object codomain)) :
    Hom (Space.product (Space.Types.space result) (TableSpace (Carried.memo keyTy result))) (SFinite.object codomain) :=
  Hom.comp kernel
    (Space.pair (Space.first _ _)
      (overlaid keyed (Hom.comp (Cache.Keyed.appendHom (entries store) key) (Space.first _ _)) (Space.second _ _)))

theorem missKernel_apply {codomain : Space SFinite.realSource} (store : (StoreSpace (Store keyTy result)).Carrier)
    (key : (Space.Types.space keyTy).Carrier)
    (kernel : Hom (Space.product (Space.Types.space result) (TableSpace (Carried.memo keyTy result)))
      (SFinite.object codomain))
    (value : (Space.Types.space result).Carrier) (table : (TableSpace (Carried.memo keyTy result)).Carrier) :
    missKernel keyed store key kernel (value, table) =
      kernel (value, Cache.Keyed.overlay keyed (entries store ++ [(key, value)]) table) := by
  show kernel (value, overlaid keyed (domain := Space.product (Space.Types.space result) (TableSpace (Carried.memo keyTy result)))
    (Hom.comp (Cache.Keyed.appendHom (entries store) key) (Space.first _ _)) (Space.second _ _)
    (value, table)) = _
  rw [overlaid_apply]
  show kernel (value, Cache.Keyed.overlay keyed (entries (Cache.Keyed.appendHom (entries store) key value)) table) = _
  rw [Cache.Keyed.appendHom_apply]
  unfold entries
  rw [FirstOrder.List.decode_encode]

def Grows {ty : Ty} (store : (StoreSpace (Store keyTy result)).Carrier)
    (point : (Space.Types.space (.product ty (Store keyTy result))).Carrier) : Prop :=
  storeWorld.le store point.2

def Appends {target : Ctx} {grade : Grade} {ty : Ty}
    (out : Code (Store keyTy result :: target) grade (.product ty (Store keyTy result)))
    (outSafe : Safe out Measure.Set.univ) : Prop :=
  ∀ (store : (StoreSpace (Store keyTy result)).Carrier) (input : (Space.Types.environment target).Carrier),
    SFinite.Concentrated
      (Space.Monad.Laws.embed grade (Space.Types.space (.product ty (Store keyTy result)))
        (Safe.Meaning.meaning out outSafe (store, input)))
      (Grows store)

theorem read_appends {source target : Ctx} (hole : Hole (Carried.memo keyTy result) base source target)
    {body : Code (keyTy :: base) .prob result} (bodySafe : Safe body Measure.Set.univ)
    {key : Val target keyTy} (keySafe : Safe key Measure.Set.univ)
    {insertion : Insertion} (safe : Safe (readCodeWith keyed body insertion hole key) Measure.Set.univ) :
    Appends (readCodeWith keyed body insertion hole key) safe := by
  intro store input
  rw [readCode_at keyed hole bodySafe keySafe store input insertion]
  split
  · next held _ =>
      rw [hitCode_embed]
      refine SFinite.concentrated_pure _ ?_
      exact Keyed.cacheExtends_refl _
  · next empty miss =>
      rw [missCode_embed hole bodySafe keySafe empty store input insertion]
      refine SFinite.concentrated_bind _ _ fun value => ?_
      let updated := extend keySafe empty store input insertion value
      show SFinite.Concentrated (SFinite.pure _ (value, updated)) (Grows store)
      refine SFinite.concentrated_pure _ ?_
      show Keyed.cacheExtends (entries store) (entries updated)
      intro other held read
      rw [extend_read keySafe empty store input insertion miss]
      exact Keyed.cacheExtends_append _ _ _ other held read

noncomputable def readKernel {codomain : Space SFinite.realSource}
    (store : (StoreSpace (Store keyTy result)).Carrier) (key : (Space.Types.space keyTy).Carrier)
    (kernel : Hom (Space.product (Space.Types.space result) (TableSpace (Carried.memo keyTy result)))
      (SFinite.object codomain)) : Hom (TableSpace (Carried.memo keyTy result)) (SFinite.object codomain) :=
  let overlay := overlaid keyed (Hom.constant _ _ store) (Hom.identity (TableSpace (Carried.memo keyTy result)))
  Hom.comp kernel
    (Space.pair (Hom.comp (Space.evaluate (Space.Types.space keyTy) (Space.Types.space result))
      (Space.pair overlay (Hom.constant _ _ key))) overlay)

theorem readKernel_apply {codomain : Space SFinite.realSource}
    (store : (StoreSpace (Store keyTy result)).Carrier) (key : (Space.Types.space keyTy).Carrier)
    (kernel : Hom (Space.product (Space.Types.space result) (TableSpace (Carried.memo keyTy result)))
      (SFinite.object codomain)) (table : (TableSpace (Carried.memo keyTy result)).Carrier) :
    readKernel keyed store key kernel table =
      kernel (Cache.Keyed.overlay keyed (entries store) table key, Cache.Keyed.overlay keyed (entries store) table) := by
  show kernel ((overlaid keyed (Hom.constant _ _ store) (Hom.identity _) table) key,
    overlaid keyed (Hom.constant _ _ store) (Hom.identity _) table) = _
  rw [overlaid_apply]
  rfl

theorem read_overlay {codomain : Space SFinite.realSource}
    (law : SFinite.Law (TableSpace (Carried.memo keyTy result)))
    (store : (StoreSpace (Store keyTy result)).Carrier) (key : (Space.Types.space keyTy).Carrier)
    (kernel : Hom (Space.product (Space.Types.space result) (TableSpace (Carried.memo keyTy result)))
      (SFinite.object codomain))
    (source : Hom (TableSpace (Carried.memo keyTy result)) (SFinite.object (Space.Types.space result)))
    (reads : ∀ table, source table = SFinite.pure _ (table key)) :
    SFinite.bind (overlayLaw keyed law store) (SFinite.bindContext source (Hom.comp kernel (Space.swap _ _))) =
      SFinite.bind law (readKernel keyed store key kernel) := by
  rw [overlayLaw_apply, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun table => ?_
  show SFinite.bind (SFinite.pure _ (overlaid keyed (Hom.constant _ _ store) (Hom.identity _) table)) _ = _
  rw [SFinite.pure_bind, SFinite.bindContext_apply, reads, SFinite.pure_bind, overlaid_apply, readKernel_apply]
  rfl

theorem read_kernel_hit {codomain : Space SFinite.realSource}
    (law : SFinite.Law (TableSpace (Carried.memo keyTy result)))
    (kernel : Hom (Space.product (Space.Types.space result) (TableSpace (Carried.memo keyTy result)))
      (SFinite.object codomain))
    {store : (StoreSpace (Store keyTy result)).Carrier} {key : (Space.Types.space keyTy).Carrier}
    {held : (Space.Types.space result).Carrier} (hit : Keyed.cacheRead (entries store) key = .inl held) :
    observe keyed law kernel (held, store) = SFinite.bind law (readKernel keyed store key kernel) := by
  rw [observe_apply]
  refine SFinite.bind_congr rfl fun table => ?_
  rw [readKernel_apply, Cache.Keyed.overlay_hit keyed table hit]
  show kernel (held, overlaid keyed (Hom.constant _ _ store) (Hom.identity _) table) = _
  rw [overlaid_apply]
  rfl

theorem read_kernel_miss {codomain : Space SFinite.realSource}
    (input : (Space.Types.environment base).Carrier)
    (kernel : Hom (Space.product (Space.Types.space result) (TableSpace (Carried.memo keyTy result)))
      (SFinite.object codomain))
    {store : (StoreSpace (Store keyTy result)).Carrier} {key : (Space.Types.space keyTy).Carrier}
    (miss : Keyed.cacheRead (entries store) key = .inr ())
    (next : (Space.Types.space result).Carrier → (StoreSpace (Store keyTy result)).Carrier)
    (read : ∀ value other, Keyed.cacheRead (entries (next value)) other =
      Keyed.cacheRead (entries store ++ [(key, value)]) other)
    {resume : Hom (Space.Types.space result) (SFinite.object codomain)}
    (resumes : ∀ value, resume value =
      observe keyed (tableLaw keyed firstOrder body bodySafe input) kernel (value, next value)) :
    SFinite.bind (Space.Monad.Laws.embed .prob (Space.Types.space result)
        (Safe.Meaning.meaning body bodySafe (key, input))) resume =
      SFinite.bind (tableLaw keyed firstOrder body bodySafe input) (readKernel keyed store key kernel) := by
  have fresh := FirstOrder.MemoCache.Keyed.lazyRead keyed firstOrder (Safe.Meaning.meaning body bodySafe)
    input key (missKernel keyed store key kernel) fun value table other agree => by
      rw [missKernel_apply, missKernel_apply, Cache.Keyed.overlay_append_agree keyed (entries store) _ value agree]
  refine Eq.trans ?_ (fresh.symm.trans ?_)
  · refine SFinite.bind_congr rfl fun value => ?_
    rw [resumes, observe_apply, SFinite.bindContext_apply]
    refine SFinite.bind_congr (tableLaw_apply keyed firstOrder body bodySafe _) fun table => ?_
    show kernel (value, overlaid keyed (Hom.constant _ _ (next value)) (Hom.identity _) table) =
      missKernel keyed store key kernel (value, table)
    rw [missKernel_apply, overlaid_apply]
    refine congrArg (fun rest => kernel (value, rest)) (Hom.ext fun point => ?_)
    rw [Cache.Keyed.overlay_apply, Cache.Keyed.overlay_apply]
    exact congrArg (Sum.elim id (fun _ => table point)) (read value point)
  · refine SFinite.bind_congr (tableLaw_apply keyed firstOrder body bodySafe _).symm fun table => ?_
    show missKernel keyed store key kernel (table key, table) = _
    rw [missKernel_apply, Cache.Keyed.overlay_append_self keyed, readKernel_apply,
      Cache.Keyed.overlay_miss keyed table miss]

theorem read_kernel {source target : Ctx} (hole : Hole (Carried.memo keyTy result) base source target)
    {key : Val target keyTy} (keySafe : Safe key Measure.Set.univ)
    (input : (Space.Types.environment target).Carrier) (store : (StoreSpace (Store keyTy result)).Carrier)
    {codomain : Space SFinite.realSource}
    (kernel : Hom (Space.product (Space.Types.space result) (TableSpace (Carried.memo keyTy result)))
      (SFinite.object codomain))
    (insertion : Insertion := .append) :
    SFinite.bind (Space.Monad.Laws.embed .prob (Space.Types.space (.product result (Store keyTy result)))
        (Safe.Meaning.meaning (readCodeWith keyed body insertion hole key) (readCodeWith_safe keyed bodySafe keySafe insertion) (store, input)))
      (observe keyed (tableLaw keyed firstOrder body bodySafe (lowered hole input)) kernel) =
    SFinite.bind (tableLaw keyed firstOrder body bodySafe (lowered hole input))
      (readKernel keyed store (Safe.Meaning.meaning key keySafe input) kernel) := by
  rw [readCode_at keyed hole bodySafe keySafe store input insertion]
  cases hit : FirstOrder.MemoCache.Keyed.cacheRead (entries store) (Safe.Meaning.meaning key keySafe input) with
  | inl held =>
      show SFinite.bind (Space.Monad.Laws.embed .prob _
        (Safe.Meaning.meaning hitCode hitCode_safe (held, (store, input)))) _ = _
      rw [hitCode_embed, SFinite.pure_bind]
      exact read_kernel_hit keyed _ kernel hit
  | inr empty =>
      have miss : FirstOrder.MemoCache.Keyed.cacheRead (entries store)
          (Safe.Meaning.meaning key keySafe input) = .inr () := hit
      show SFinite.bind (Space.Monad.Laws.embed .prob _
        (Safe.Meaning.meaning (missCode hole body key insertion) (missCode_safe bodySafe keySafe insertion)
          (empty, (store, input)))) _ = _
      rw [missCode_embed hole bodySafe keySafe empty store input insertion, SFinite.bind_assoc]
      refine read_kernel_miss keyed firstOrder body bodySafe _ kernel miss
        (extend keySafe empty store input insertion) (extend_read keySafe empty store input insertion miss)
        fun value => ?_
      exact SFinite.pure_bind _ _

end Read

/-! ### Branches and lifts -/

theorem swapTop_at {target : Ctx} {bound : Ty} (value : (Space.Types.space bound).Carrier)
    (store : (StoreSpace storeTy).Carrier) (input : (Space.Types.environment target).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (storeTy :: bound :: target) ty),
      Space.Types.lookup (swapTop (store := storeTy) boundVar) (value, (store, input)) =
        Space.Types.lookup boundVar (store, (value, input))
  | _, .head => rfl
  | _, .tail .head => rfl
  | _, .tail (.tail _) => rfl

theorem lift_embed {context : Ctx} {ty : Ty} (code : Code context .prob ty)
    (safe : Safe (Phrase.lift code) Measure.Set.univ) (codeSafe : Safe code Measure.Set.univ)
    (point : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (Phrase.lift code) safe point =
      Space.Monad.Laws.embed .prob (Space.Types.space ty) (Safe.Meaning.meaning code codeSafe point) := by
  rw [Safe.Meaning.meaning_apply, Safe.Meaning.meaning_apply]
  exact Safe.lift_apply code safe _

/-! ### Folds -/

section FoldSubst

variable {target : Ctx}

theorem foldSubst_safe {element state : Ty} :
    ∀ {ty : Ty} (boundVar : Var (storeTy :: element :: state :: target) ty),
      Safe (foldSubst (store := storeTy) (target := target) (element := element) (state := state)
        boundVar) Measure.Set.univ
  | _, .head => Safe.projectSecond (Safe.var _)
  | _, .tail .head => Safe.var _
  | _, .tail (.tail .head) => Safe.projectFirst (Safe.var _)
  | _, .tail (.tail (.tail _)) => Safe.var _

theorem foldSubst_at {element state : Ty} (y : (Space.Types.space element).Carrier)
    (value : (Space.Types.space state).Carrier) (after store : (StoreSpace storeTy).Carrier)
    (input : (Space.Types.environment target).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (storeTy :: element :: state :: target) ty),
      Safe.Meaning.meaning (foldSubst (store := storeTy) (target := target) boundVar)
          (foldSubst_safe boundVar) (y, ((value, after), (store, input))) =
        Space.Types.lookup boundVar (after, (y, (value, input)))
  | _, .head => by
      refine (Safe.Rules.projectSecond_apply (.var (.tail .head)) (Safe.projectSecond (Safe.var _))
        (Safe.var _) _).trans ?_
      rw [Safe.Values.var_apply]
      rfl
  | _, .tail .head => Safe.Values.var_apply .head (Safe.var _) _
  | _, .tail (.tail .head) => by
      refine (Safe.Rules.projectFirst_apply (.var (.tail .head)) (Safe.projectFirst (Safe.var _))
        (Safe.var _) _).trans ?_
      rw [Safe.Values.var_apply]
      rfl
  | _, .tail (.tail (.tail boundVar)) => Safe.Values.var_apply (.tail (.tail (.tail boundVar))) _ _

end FoldSubst

noncomputable def foldStepAt {source : Ctx} {grade : Grade} {element state : Ty}
    (step : Code (element :: state :: source) grade state) (stepSafe : Safe step Measure.Set.univ)
    (family : Hom Material (Space.Types.environment source)) :
    Hom (Space.product Material
      (Space.product (Space.Types.space element) (Space.Types.space state)))
      (SFinite.object (Space.Types.space state)) :=
  Hom.comp (Space.Monad.Laws.embed grade _)
    (Hom.comp (Safe.Meaning.meaning step stepSafe)
      (Space.pair (Hom.comp (Space.first _ _) (Space.second _ _))
        (Space.pair (Hom.comp (Space.second _ _) (Space.second _ _))
          (Hom.comp family (Space.first _ _)))))

noncomputable def foldTargetStepAt {target : Ctx} {grade : Grade} {element state : Ty}
    (step : Code (storeTy :: element :: state :: target) grade (.product state storeTy))
    (stepSafe : Safe step Measure.Set.univ) (input : (Space.Types.environment target).Carrier) :
    (Space.Types.space element).Carrier →
      Hom (Space.product (Space.Types.space state) (StoreSpace storeTy))
        (SFinite.object (Space.product (Space.Types.space state) (StoreSpace storeTy))) := fun row =>
  Hom.comp (Space.Monad.Laws.embed grade _)
    (Hom.comp (Safe.Meaning.meaning step stepSafe)
      (Space.pair (Space.second _ _) (Space.pair (Hom.constant _ _ row)
        (Space.pair (Space.first _ _) (Hom.constant _ _ input)))))

theorem foldM_source_family {source : Ctx} {grade : Grade} {element state : Ty}
    (initial : Code source grade state) (step : Code (element :: state :: source) grade state)
    (rows : Val source (.list element))
    (safe : Safe (Phrase.foldM initial step rows) Measure.Set.univ)
    (initialSafe : Safe initial Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (rowsSafe : Safe rows Measure.Set.univ)
    (family : Hom Material (Space.Types.environment source))
    (rowValue : (Space.Types.space (.list element)).Carrier)
    (rowsAt : Hom.comp (Safe.Meaning.meaning rows rowsSafe) family = Hom.constant _ _ rowValue) :
    Hom.comp (Space.Monad.Laws.embed grade _)
        (Hom.comp (Safe.Meaning.meaning (Phrase.foldM initial step rows) safe) family) =
      SFinite.bindContext
        (Hom.comp (Space.Monad.Laws.embed grade _)
          (Hom.comp (Safe.Meaning.meaning initial initialSafe) family))
        (Simulate.foldSource (foldStepAt step stepSafe family)
          ((FirstOrder.List.decode rowValue).map (Hom.constant _ _))) := by
  have restAt : ∀ (rest : List (Space.Types.space element).Carrier) (table : Material.Carrier)
      (value : (Space.Types.space state).Carrier),
      Simulate.foldSource (foldStepAt step stepSafe family) (rest.map (Hom.constant _ _)) (table, value) =
        Fold.Rule.Fold.rest step stepSafe (family table) rest value := by
    intro rest table
    induction rest with
    | nil => intro value; rw [List.map_nil, Simulate.foldSource]; rfl
    | cons row rest holds =>
        intro value
        rw [List.map_cons, Simulate.foldSource, SFinite.bindContext_apply, Fold.Rule.Fold.rest_cons]
        exact SFinite.bind_congr rfl fun after => holds after
  refine Hom.ext fun table => ?_
  show Space.Monad.Laws.embed grade (Space.Types.space state)
    (Safe.Meaning.meaning (Phrase.foldM initial step rows) safe (family table)) = _
  have sameRows : Safe.Meaning.meaning rows rowsSafe (family table) = rowValue :=
    congrArg (fun reading => reading table) rowsAt
  rw [Fold.Rule.foldM_embed initial step rows safe initialSafe stepSafe rowsSafe, sameRows,
    SFinite.bindContext_apply]
  exact SFinite.bind_congr rfl fun value => (restAt _ table value).symm

theorem foldM_target_at {target : Ctx} {grade : Grade} {element state : Ty}
    (initial : Code (storeTy :: target) grade (.product state storeTy))
    (step : Code (storeTy :: element :: state :: target) grade (.product state storeTy))
    (rows : Val target (.list element))
    (safe : Safe (Phrase.foldM initial (step.subst foldSubst) (rows.weaken storeTy)) Measure.Set.univ)
    (initialSafe : Safe initial Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (rowsSafe : Safe rows Measure.Set.univ) (input : (Space.Types.environment target).Carrier) :
    targetAt (Phrase.foldM initial (step.subst foldSubst) (rows.weaken storeTy)) safe input =
      Hom.comp (SFinite.extend (Simulate.foldTarget (foldTargetStepAt step stepSafe input)
        (FirstOrder.List.decode (Safe.Meaning.meaning rows rowsSafe input))))
        (targetAt initial initialSafe input) := by
  have substSafe := Safe.subst step _ foldSubst_safe stepSafe
  have weakSafe : Safe (rows.weaken storeTy) Measure.Set.univ := Safe.rename rows _ rowsSafe
  have restAt : ∀ (store : (StoreSpace storeTy).Carrier) (rest : List (Space.Types.space element).Carrier)
      (value : (Space.Types.space state).Carrier) (after : (StoreSpace storeTy).Carrier),
      Simulate.foldTarget (foldTargetStepAt step stepSafe input) rest (value, after) =
        Fold.Rule.Fold.rest (step.subst foldSubst) substSafe (store, input) rest (value, after) := by
    intro store rest
    induction rest with
    | nil => intro value after; rw [Simulate.foldTarget]; rfl
    | cons row rest holds =>
        intro value after
        rw [Simulate.foldTarget, Fold.Rule.Fold.rest_cons, Safe.Meaning.subst_at step stepSafe foldSubst
          foldSubst_safe substSafe (row, ((value, after), (store, input))) (after, (row, (value, input)))
          (foldSubst_at row value after store input)]
        show SFinite.bind (foldTargetStepAt step stepSafe input row (value, after))
          (Simulate.foldTarget (foldTargetStepAt step stepSafe input) rest) = _
        refine SFinite.bind_congr rfl fun point => ?_
        obtain ⟨value', after'⟩ := point
        exact holds value' after'
  refine Hom.ext fun store => ?_
  show Space.Monad.Laws.embed grade (Space.Types.space (.product state storeTy))
    (Safe.Meaning.meaning (Phrase.foldM initial (step.subst foldSubst) (rows.weaken storeTy))
      safe (store, input)) = _
  rw [Fold.Rule.foldM_embed initial (step.subst foldSubst) (rows.weaken storeTy) safe
    initialSafe substSafe weakSafe, Safe.Meaning.weaken rows rowsSafe weakSafe store input]
  refine SFinite.bind_congr rfl fun point => ?_
  obtain ⟨value, after⟩ := point
  exact (restAt store _ value after).symm

theorem foldM_family_values {source target : Ctx} {grade : Grade} {element state passed : Ty}
    (realize : Hom (StoreSpace storeTy) (SFinite.object Material))
    (world : Simulate.World (StoreSpace storeTy))
    (values : Hom Material (Space.Types.space state) →
      (Space.Types.space passed).Carrier → (StoreSpace storeTy).Carrier → Prop)
    (initial : Code source grade state) (step : Code (element :: state :: source) grade state)
    (rows : Val source (.list element))
    (initial' : Code (storeTy :: target) grade (.product passed storeTy))
    (step' : Code (storeTy :: element :: passed :: target) grade (.product passed storeTy))
    (rowsKept : Val target (.list element))
    (safe : Safe (Phrase.foldM initial step rows) Measure.Set.univ)
    (outSafe : Safe (Phrase.foldM initial' (step'.subst foldSubst) (rowsKept.weaken storeTy)) Measure.Set.univ)
    (initialSafe : Safe initial Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (rowsSafe : Safe rows Measure.Set.univ)
    (initialSafe' : Safe initial' Measure.Set.univ) (stepSafe' : Safe step' Measure.Set.univ)
    (keptSafe : Safe rowsKept Measure.Set.univ)
    (family : Hom Material (Space.Types.environment source))
    (input : (Space.Types.environment target).Carrier) (start : (StoreSpace storeTy).Carrier)
    (rowsAt : Hom.comp (Safe.Meaning.meaning rows rowsSafe) family =
      Hom.constant _ _ (Safe.Meaning.meaning rowsKept keptSafe input))
    (initialSquare : Simulate.Square Simulate.Observation.equal realize world
      values
      (Hom.comp (Space.Monad.Laws.embed grade _) (Hom.comp (Safe.Meaning.meaning initial initialSafe) family))
      (targetAt initial' initialSafe' input) start)
    (stepSquares : ∀ row value value' later, world.le start later → values value value' later →
      Simulate.Square Simulate.Observation.equal realize world
        values
        (Hom.comp (Space.Monad.Laws.embed grade _) (Hom.comp (Safe.Meaning.meaning step stepSafe)
          (Space.pair (Hom.constant _ _ row) (Space.pair value family))))
        (targetAt step' stepSafe' (row, (value', input))) later) :
    Simulate.Square Simulate.Observation.equal realize world
      values
      (Hom.comp (Space.Monad.Laws.embed grade _)
        (Hom.comp (Safe.Meaning.meaning (Phrase.foldM initial step rows) safe) family))
      (targetAt (Phrase.foldM initial' (step'.subst foldSubst) (rowsKept.weaken storeTy)) outSafe input) start := by
  let ys := FirstOrder.List.decode (Safe.Meaning.meaning rowsKept keptSafe input)
  let rowAt : (Space.Types.space element).Carrier → Hom Material (Space.Types.space element) :=
    Hom.constant _ _
  let stepAt := foldStepAt step stepSafe family
  let stepAt' := foldTargetStepAt step' stepSafe' input
  rw [foldM_source_family initial step rows safe initialSafe stepSafe rowsSafe family _ rowsAt,
    foldM_target_at initial' step' rowsKept outSafe initialSafe' stepSafe' keptSafe input]
  have rowsRelated : ∀ rest : List (Space.Types.space element).Carrier,
      Simulate.RowsRelated (fun row row' =>
          row = Hom.comp (Space.first (Space.Types.space element) Material)
            (Space.pairLeft _ Material row'))
        (rest.map rowAt) rest := by
    intro rest
    induction rest with
    | nil => exact .nil
    | cons row rest holds => exact .cons rfl holds
  have stepSquare : ∀ row row' value value' (later : (StoreSpace storeTy).Carrier),
      world.le start later →
      row = Hom.comp (Space.first (Space.Types.space element) Material)
        (Space.pairLeft _ Material row') →
      values value value' later →
      Simulate.Square Simulate.Observation.equal realize world
        values
        (Hom.comp stepAt (Space.pair (Hom.identity _) (Space.pair row value)))
        (Hom.comp (stepAt' row') (Space.pairLeft _ _ value')) later := by
    intro row row' value value' later above relatesRow relatesValue
    subst relatesRow
    intro observed continuation continuation' related
    exact stepSquares row' value value' later above relatesValue continuation continuation' related
  intro observed continuation continuation' related
  refine Simulate.Square.bind
    (bound := values)
    initialSquare (fun value value' later above relates => ?_) continuation continuation' related
  intro observed' next next' relatedNext
  exact Simulate.Square.foldM (start := start)
    (fun row row' value value' at_ higher => stepSquare row row' value value' at_ higher)
    (rowsRelated ys) later above relates next next' relatedNext


/-! ### State loops -/

section LoopStep

variable {target : Ctx}

theorem distribute_safe {context : Ctx} {state answer : Ty} :
    Safe (distribute (store := storeTy) (context := context) (state := state) (answer := answer))
      Measure.Set.univ :=
  sumCases_safe (Safe.projectFirst (Safe.var _))
    (Safe.ret (Safe.inl (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _)))))
    (Safe.ret (Safe.inr (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _)))))

theorem outcome_safe {state answer : Ty} {grade : Grade}
    {step : Code (storeTy :: state :: target) grade (.product (.sum state answer) storeTy)}
    (stepSafe : Safe step Measure.Set.univ) : Safe (outcome step) Measure.Set.univ := by
  cases grade
  · exact Safe.bind (Safe.subst step _ unpair_safe stepSafe) distribute_safe
  · exact Safe.bind (Safe.subst step _ unpair_safe stepSafe) (Safe.lift distribute_safe)

/-- A kernel on a loop step's outcome, read at the outcome and the store beside
it. -/
noncomputable def distributeKernel {state answer : Ty} {codomain : Space.{0, 0} SFinite.realSource}
    (kernel : Hom (Space.Types.space (.sum (.product state storeTy) (.product answer storeTy)))
      (SFinite.object codomain)) :
    Hom (Space.Types.space (.product (.sum state answer) storeTy)) (SFinite.object codomain) :=
  Space.uncurry (Space.copair
    (Space.curry (Hom.comp kernel (Space.inl (Space.Types.space (.product state storeTy))
      (Space.Types.space (.product answer storeTy)))))
    (Space.curry (Hom.comp kernel (Space.inr (Space.Types.space (.product state storeTy))
      (Space.Types.space (.product answer storeTy))))))

theorem distribute_bind {context : Ctx} {state answer : Ty} {codomain : Space.{0, 0} SFinite.realSource}
    (kernel : Hom (Space.Types.space (.sum (.product state storeTy) (.product answer storeTy)))
      (SFinite.object codomain))
    (current : (Space.Types.space (.sum state answer)).Carrier) (after : (StoreSpace storeTy).Carrier)
    (outer : (Space.Types.environment context).Carrier) :
    SFinite.bind
        (Space.Monad.Laws.embed .prob _
          (Safe.Meaning.meaning (distribute (store := storeTy) (context := context) (state := state)
            (answer := answer)) distribute_safe ((current, after), outer)))
        kernel =
      distributeKernel kernel (current, after) := by
  have leftSafe : Safe (Phrase.inl (right := .product answer storeTy)
      (Phrase.pair (Phrase.var (context := state :: .product (.sum state answer) storeTy :: context)
        .head) (Phrase.projectSecond (Phrase.var (.tail .head))))) Measure.Set.univ :=
    Safe.inl (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _)))
  have rightSafe : Safe (Phrase.inr (left := .product state storeTy)
      (Phrase.pair (Phrase.var (context := answer :: .product (.sum state answer) storeTy :: context)
        .head) (Phrase.projectSecond (Phrase.var (.tail .head))))) Measure.Set.univ :=
    Safe.inr (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _)))
  refine (congrArg (fun law => SFinite.bind (Space.Monad.Laws.embed .prob _ law) kernel)
    (Safe.Meaning.sumCases_everywhere _ _ _ distribute_safe (Safe.projectFirst (Safe.var _))
      (Safe.ret leftSafe) (Safe.ret rightSafe) ((current, after), outer))).trans ?_
  rw [Space.Operations.sumCases_apply,
    Safe.Rules.projectFirst_apply (.var .head) (Safe.projectFirst (Safe.var _)) (Safe.var _),
    Safe.Values.var_apply]
  cases current with
  | inl next =>
      refine (congrArg (fun law => SFinite.bind law kernel)
        (ret_embed _ (Safe.ret leftSafe) leftSafe (next, ((Sum.inl next, after), outer)))).trans ?_
      rw [SFinite.pure_bind, Safe.Rules.inl_apply _ _ (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _))),
        Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.projectSecond (Safe.var _)), Safe.Values.var_apply,
        Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Values.var_apply]
      rfl
  | inr done =>
      refine (congrArg (fun law => SFinite.bind law kernel)
        (ret_embed _ (Safe.ret rightSafe) rightSafe (done, ((Sum.inr done, after), outer)))).trans ?_
      rw [SFinite.pure_bind, Safe.Rules.inr_apply _ _ (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _))),
        Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.projectSecond (Safe.var _)), Safe.Values.var_apply,
        Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Values.var_apply]
      rfl

/-- A translated loop step runs the step at the carried state and store, then
reads its outcome beside the store it leaves. -/
theorem outcome_bind {state answer : Ty} {grade : Grade}
    (step : Code (storeTy :: state :: target) grade (.product (.sum state answer) storeTy))
    (stepSafe : Safe step Measure.Set.univ) (safe : Safe (outcome step) Measure.Set.univ)
    (value : (Space.Types.space state).Carrier) (after store : (StoreSpace storeTy).Carrier)
    (input : (Space.Types.environment target).Carrier) {codomain : Space.{0, 0} SFinite.realSource}
    (kernel : Hom (Space.Types.space (.sum (.product state storeTy) (.product answer storeTy)))
      (SFinite.object codomain)) :
    SFinite.bind
        (Space.Monad.Laws.embed grade
          (Space.Types.space (.sum (.product state storeTy) (.product answer storeTy)))
          (Safe.Meaning.meaning (outcome step) safe ((value, after), (store, input))))
        kernel =
      SFinite.bind
        (Space.Monad.Laws.embed grade (Space.Types.space (.product (.sum state answer) storeTy))
          (Safe.Meaning.meaning step stepSafe (after, (value, input))))
        (distributeKernel kernel) := by
  have substSafe : Safe (step.subst unpair) Measure.Set.univ := Safe.subst step _ unpair_safe stepSafe
  have stepAt := Safe.Meaning.subst_at step stepSafe unpair unpair_safe substSafe
    ((value, after), (store, input)) (after, (value, input)) (unpair_at value after store input)
  cases grade
  · refine (congrArg (fun law => SFinite.bind law kernel)
      (Safe.Meaning.bind_embed_everywhere (step.subst unpair) distribute safe substSafe distribute_safe
        ((value, after), (store, input)))).trans ?_
    rw [SFinite.bind_assoc, stepAt]
    refine SFinite.bind_congr rfl fun point => ?_
    obtain ⟨current, later⟩ := point
    exact distribute_bind (context := .product state storeTy :: storeTy :: target) kernel
      current later ((value, after), (store, input))
  · refine (congrArg (fun law => SFinite.bind law kernel)
      (Safe.Meaning.bind_embed_everywhere (step.subst unpair) (Phrase.lift distribute) safe substSafe
        (Safe.lift distribute_safe) ((value, after), (store, input)))).trans ?_
    rw [SFinite.bind_assoc, stepAt]
    refine SFinite.bind_congr rfl fun point => ?_
    obtain ⟨current, later⟩ := point
    refine (congrArg (fun law => SFinite.bind law kernel)
      (lift_embed (context := .product (.sum state answer) storeTy ::
          .product state storeTy :: storeTy :: target)
        (distribute (store := storeTy) (state := state) (answer := answer)) (Safe.lift distribute_safe)
        distribute_safe ((current, later), ((value, after), (store, input))))).trans ?_
    exact distribute_bind (context := .product state storeTy :: storeTy :: target) kernel
      current later ((value, after), (store, input))

end LoopStep

/-- A loop step as a family over the state and the loop's environment. -/
noncomputable def loopStep {context : Ctx} {grade : Grade} {state answer : Ty}
    (step : Code (state :: context) grade (.sum state answer)) (stepSafe : Safe step Measure.Set.univ) :
    Hom (Space.product (Space.Types.space state) (Space.Types.environment context))
      (SFinite.object (Space.Types.space (.sum state answer))) :=
  Hom.comp (Space.Monad.Laws.embed grade _) (Safe.Meaning.meaning step stepSafe)

noncomputable def loopSourceStepAt {source : Ctx} {grade : Grade} {state answer : Ty}
    (step : Code (state :: source) grade (.sum state answer)) (stepSafe : Safe step Measure.Set.univ)
    (family : Hom Material (Space.Types.environment source)) :
    Hom (Space.product (Space.Types.space state) Material)
      (SFinite.object (Space.Types.space (.sum state answer))) :=
  Hom.comp (loopStep step stepSafe)
    (Space.pair (Space.first _ _) (Hom.comp family (Space.second _ _)))

noncomputable def loopTargetStepAt {target : Ctx} {grade : Grade} {state answer : Ty}
    (step : Code (storeTy :: state :: target) grade (.product (.sum state answer) storeTy))
    (stepSafe : Safe step Measure.Set.univ) (input : (Space.Types.environment target).Carrier) :
    Hom (Space.product (Space.Types.space state) (StoreSpace storeTy))
      (SFinite.object (Space.product (Space.Types.space (.sum state answer)) (StoreSpace storeTy))) :=
  Hom.comp (Space.Monad.Laws.embed grade _)
    (Hom.comp (Safe.Meaning.meaning step stepSafe)
      (Space.pair (Space.second _ _) (Space.pair (Space.first _ _) (Hom.constant _ _ input))))

theorem stateFix_source_family {source : Ctx} {grade : Grade} {state answer : Ty}
    (initial : Val source state) (step : Code (state :: source) grade (.sum state answer))
    (safe : Safe (Code.stateFix initial step) Measure.Set.univ)
    (initialSafe : Safe initial Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (family : Hom Material (Space.Types.environment source)) :
    Hom.comp (Space.Monad.Laws.embed .sfin _)
        (Hom.comp (Safe.Meaning.meaning (Code.stateFix initial step) safe) family) =
      Hom.comp (SFinite.least (SFinite.stateLoop (SFinite.carried (loopSourceStepAt step stepSafe family))))
        (Space.pair (Hom.comp (Safe.Meaning.meaning initial initialSafe) family) (Hom.identity _)) := by
  refine Hom.ext fun table => ?_
  show Safe.Meaning.meaning (Code.stateFix initial step) safe (family table) = _
  refine (Safe.Meaning.meaning_apply _ safe _).trans ((Fix.StateLoop.stateFix_get_of_safe initial
    step safe initialSafe stepSafe ⟨_, trivial⟩).trans ?_)
  rw [← Safe.Meaning.meaning_apply]
  have fixed : Hom.comp (loopSourceStepAt step stepSafe family)
        (Space.pair (Hom.identity _) (Hom.constant _ _ table)) =
      Hom.comp (Hom.comp (Space.Monad.Laws.embed grade (Space.Types.space (.sum state answer)))
        (Safe.Meaning.meaning step stepSafe))
        (Space.pair (Hom.identity _) (Hom.constant _ _ (family table))) :=
    Hom.ext fun _ => rfl
  rw [← fixed]
  exact congrArg (fun reading : SFinite.FamilyHom _ _ =>
    reading (Safe.Meaning.meaning initial initialSafe (family table)))
    (SFinite.least_carried (loopSourceStepAt step stepSafe family) table)

theorem stateFix_target_at {target : Ctx} {grade : Grade} {state answer : Ty}
    (initial : Val target state)
    (step : Code (storeTy :: state :: target) grade (.product (.sum state answer) storeTy))
    (safe : Safe (Code.stateFix (.pair (initial.weaken storeTy) (.var .head)) (outcome step))
      Measure.Set.univ)
    (initialSafe : Safe initial Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (input : (Space.Types.environment target).Carrier) :
    targetAt (Code.stateFix (.pair (initial.weaken storeTy) (.var .head)) (outcome step)) safe input =
      Hom.comp (SFinite.least (SFinite.stateLoop (Simulate.loopStep (loopTargetStepAt step stepSafe input))))
        (Space.pairLeft _ (StoreSpace storeTy) (Safe.Meaning.meaning initial initialSafe input)) := by
  have weakSafe : Safe (initial.weaken storeTy) Measure.Set.univ := Safe.rename _ _ initialSafe
  have initialSafe' := Safe.pair weakSafe (Safe.var (Var.head (ty := storeTy) (context := target)))
  have outcomeSafe := outcome_safe stepSafe
  let start := Safe.Meaning.meaning initial initialSafe input
  have initialAt : ∀ store : (StoreSpace storeTy).Carrier,
      Safe.meaningOn (Phrase.pair (initial.weaken storeTy) (.var .head))
        Measure.Set.univ initialSafe' ⟨(store, input), trivial⟩ = (start, store) := by
    intro store
    rw [← Safe.Meaning.meaning_apply, Safe.Rules.pair_apply _ _ _ weakSafe (Safe.var _),
      Safe.Meaning.weaken initial initialSafe weakSafe, Safe.Values.var_apply]
    rfl
  have stepFamily : ∀ store : (StoreSpace storeTy).Carrier,
      Hom.comp (Hom.comp (Space.Monad.Laws.embed grade
          (Space.Types.space (.sum (.product state storeTy) (.product answer storeTy))))
          (Safe.Meaning.meaning (outcome step) outcomeSafe))
        (Space.pair (Hom.identity _)
          (Hom.constant _ (Space.Types.environment (storeTy :: target)) (store, input))) =
      Simulate.loopStep (loopTargetStepAt step stepSafe input) := by
    intro store
    refine Hom.ext fun point => ?_
    obtain ⟨value, after⟩ := point
    show _ = SFinite.bind (Space.Monad.Laws.embed grade
      (Space.Types.space (.product (.sum state answer) storeTy))
      (Safe.Meaning.meaning step stepSafe (after, (value, input))))
      (Hom.comp (SFinite.unit _) Simulate.distribute)
    refine (SFinite.bind_unit _).symm.trans ((outcome_bind step stepSafe outcomeSafe value after
      store input (SFinite.unit _)).trans (SFinite.bind_congr rfl fun point => ?_))
    obtain ⟨current, later⟩ := point
    cases current <;> rfl
  refine Hom.ext fun store => ?_
  show Safe.Meaning.meaning (Code.stateFix _ (outcome step)) safe (store, input) = _
  refine (Safe.Meaning.meaning_apply _ safe _).trans ((Fix.StateLoop.stateFix_get_of_safe _ _
    safe initialSafe' outcomeSafe ⟨(store, input), trivial⟩).trans ?_)
  rw [initialAt store]
  exact congrArg (fun reading : SFinite.FamilyHom _ _ => SFinite.least (SFinite.stateLoop reading)
    (start, store)) (stepFamily store)

theorem stateFix_family_values {source target : Ctx} {grade : Grade} {state answer state' answer' : Ty}
    (realize : Hom (StoreSpace storeTy) (SFinite.object Material))
    (world : Simulate.World (StoreSpace storeTy))
    (states : Hom Material (Space.Types.space state) →
      (Space.Types.space state').Carrier → (StoreSpace storeTy).Carrier → Prop)
    (values : Hom Material (Space.Types.space answer) →
      (Space.Types.space answer').Carrier → (StoreSpace storeTy).Carrier → Prop)
    (initial : Val source state) (step : Code (state :: source) grade (.sum state answer))
    (initialKept : Val target state')
    (step' : Code (storeTy :: state' :: target) grade (.product (.sum state' answer') storeTy))
    (safe : Safe (Code.stateFix initial step) Measure.Set.univ)
    (outSafe : Safe (Code.stateFix (.pair (initialKept.weaken storeTy) (.var .head)) (outcome step')) Measure.Set.univ)
    (initialSafe : Safe initial Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (keptSafe : Safe initialKept Measure.Set.univ) (stepSafe' : Safe step' Measure.Set.univ)
    (family : Hom Material (Space.Types.environment source))
    (input : (Space.Types.environment target).Carrier) (start : (StoreSpace storeTy).Carrier)
    (initialAt : states (Hom.comp (Safe.Meaning.meaning initial initialSafe) family)
      (Safe.Meaning.meaning initialKept keptSafe input) start)
    (stepSquares : ∀ value value' later, world.le start later → states value value' later →
      Simulate.Square Simulate.Observation.equal realize world
        (Simulate.sumRelation states values)
        (Hom.comp (Space.Monad.Laws.embed grade _) (Hom.comp (Safe.Meaning.meaning step stepSafe)
          (Space.pair value family)))
        (targetAt step' stepSafe' (value', input)) later) :
    Simulate.Square Simulate.Observation.equal realize world
      values
      (Hom.comp (Space.Monad.Laws.embed .sfin _)
        (Hom.comp (Safe.Meaning.meaning (Code.stateFix initial step) safe) family))
      (targetAt (Code.stateFix (.pair (initialKept.weaken storeTy) (.var .head)) (outcome step')) outSafe input) start := by
  let stepAt := loopSourceStepAt step stepSafe family
  let stepAt' := loopTargetStepAt step' stepSafe' input
  rw [stateFix_source_family initial step safe initialSafe stepSafe family,
    stateFix_target_at initialKept step' outSafe keptSafe stepSafe' input]
  have stepSquare : ∀ current current' (later : (StoreSpace storeTy).Carrier),
      world.le start later → states current current' later →
      Simulate.Square Simulate.Observation.equal realize world (Simulate.sumRelation states values)
        (Hom.comp stepAt (Space.pair current (Hom.identity _)))
        (Hom.comp stepAt' (Space.pairLeft _ _ current')) later := by
    intro current current' later above relates
    exact stepSquares current current' later above relates
  intro observed continuation continuation' related
  exact Simulate.Square.stateFix
    (fun current current' later above => stepSquare current current' later above) initialAt
    continuation continuation' related

section RankStep

theorem rankPair_single_safe {state : Ty} :
    ∀ {ty : Ty} (boundVar : Var [state] ty),
      Safe (stateOnly (state := state) (store := storeTy) boundVar)
        Measure.Set.univ
  | _, .head => Safe.projectFirst (Safe.var _)

theorem rankPair_safe {state rankTy : Ty} {rank : Val [state] rankTy}
    (rankSafe : Safe rank Measure.Set.univ) :
    Safe (rankPair (store := storeTy) rank) Measure.Set.univ :=
  Safe.subst rank _ rankPair_single_safe rankSafe

theorem rankPair_apply {state rankTy : Ty} (rank : Val [state] rankTy)
    (rankSafe : Safe rank Measure.Set.univ)
    (pair : (Space.Types.space (.product state storeTy)).Carrier) :
    Safe.Meaning.meaning (rankPair (store := storeTy) rank) (rankPair_safe rankSafe) (pair, ()) =
      Safe.Meaning.meaning rank rankSafe (pair.1, ()) :=
  Safe.Meaning.subst_at rank rankSafe _ rankPair_single_safe (rankPair_safe rankSafe)
    (pair, ()) (pair.1, ()) fun
      | .head => by
          refine (Safe.Rules.projectFirst_apply (.var .head) (Safe.projectFirst (Safe.var _))
            (Safe.var _) _).trans ?_
          rw [Safe.Values.var_apply]
          rfl

theorem rankUnpair_safe {againTy state : Ty} {target : Ctx} :
    ∀ {ty : Ty} (boundVar : Var (storeTy :: state :: againTy :: target) ty),
      Safe (rankUnpair (store := storeTy) (target := target) (againTy := againTy) (state := state) boundVar)
        Measure.Set.univ
  | _, .head => Safe.projectSecond (Safe.var _)
  | _, .tail .head => Safe.projectFirst (Safe.var _)
  | _, .tail (.tail .head) => Safe.var _
  | _, .tail (.tail (.tail _)) => Safe.var _

theorem rankUnpair_at {againTy state : Ty} {target : Ctx}
    (value : (Space.Types.space state).Carrier)
    (after store : (StoreSpace storeTy).Carrier)
    (handle : (Space.Types.space againTy).Carrier)
    (input : (Space.Types.environment target).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (storeTy :: state :: againTy :: target) ty),
      Safe.Meaning.meaning
          (rankUnpair (store := storeTy) (target := target) (againTy := againTy) (state := state) boundVar)
          (rankUnpair_safe boundVar) ((value, after), (handle, (store, input))) =
        Space.Types.lookup boundVar (after, (value, (handle, input)))
  | _, .head => by
      refine (Safe.Rules.projectSecond_apply (.var .head) (Safe.projectSecond (Safe.var _))
        (Safe.var _) _).trans ?_
      rw [Safe.Values.var_apply]
      rfl
  | _, .tail .head => by
      refine (Safe.Rules.projectFirst_apply (.var .head) (Safe.projectFirst (Safe.var _))
        (Safe.var _) _).trans ?_
      rw [Safe.Values.var_apply]
      rfl
  | _, .tail (.tail .head) => Safe.Values.var_apply (.tail .head) _ _
  | _, .tail (.tail (.tail boundVar)) => Safe.Values.var_apply (.tail (.tail (.tail boundVar))) _ _

theorem callRankAgain_safe {state answer : Ty} {target : Ctx}
    {targetAgain : Var target (RankAgainCarried storeTy state answer)}
    {argument : Val target state} (argumentSafe : Safe argument Measure.Set.univ) :
    Safe (callRankAgain (store := storeTy) targetAgain argument) Measure.Set.univ :=
  Safe.bind
    (Safe.force (Safe.app (Safe.var _) (Safe.pair (Safe.rename _ _ argumentSafe) (Safe.var _))))
    (sumCases_safe (Safe.var _)
      (Safe.ret (Safe.pair (Safe.inl Safe.unit) (Safe.var _)))
      (Safe.ret (Safe.pair (Safe.inr (Safe.projectFirst (Safe.var _))) (Safe.projectSecond (Safe.var _)))))

theorem curriedRankAgain_safe {state answer : Ty} :
    Safe (curriedRankAgain (store := storeTy) (state := state) (answer := answer)) Measure.Set.univ :=
  Safe.lam (Safe.lam (Safe.thunk (callRankAgain_safe
    (storeTy := storeTy) (state := state) (answer := answer)
    (target := [state, RankAgainCarried storeTy state answer]) (targetAgain := .tail .head)
    (Safe.var .head))))

theorem callRankAgain_embed {state answer : Ty} {target : Ctx}
    (targetAgain : Var target (RankAgainCarried storeTy state answer))
    (argument : Val target state) (argumentSafe : Safe argument Measure.Set.univ)
    (safe : Safe (callRankAgain (store := storeTy) targetAgain argument) Measure.Set.univ)
    (store : (StoreSpace storeTy).Carrier) (input : (Space.Types.environment target).Carrier) :
    Space.Monad.Laws.embed .prob _
      (Safe.Meaning.meaning (callRankAgain (store := storeTy) targetAgain argument) safe (store, input)) =
      SFinite.bind
        (Space.Monad.Laws.embed .prob _
          ((show Hom (Space.Types.space (.product state storeTy))
              (Space.Monad.laws .prob (Space.Types.space (.sum .unit (.product answer storeTy)))) from
            Space.Types.lookup targetAgain input)
            (Safe.Meaning.meaning argument argumentSafe input, store)))
        (Hom.comp (Space.Monad.Laws.embed .prob _)
          (Hom.comp
            (Safe.Meaning.meaning
              (Phrase.sumCases (.var .head)
                (.ret (.pair (.inl .unit) (.var (.tail (.tail .head)))))
                (.ret (.pair (.inr (.projectFirst (.var .head))) (.projectSecond (.var .head)))) :
                Code (.sum .unit (.product answer storeTy) :: storeTy :: target) .prob
                  (.product (.sum .unit answer) storeTy))
              (sumCases_safe (Safe.var _)
                (Safe.ret (Safe.pair (Safe.inl Safe.unit) (Safe.var _)))
                (Safe.ret (Safe.pair (Safe.inr (Safe.projectFirst (Safe.var _)))
                  (Safe.projectSecond (Safe.var _))))))
            (Space.pair (Hom.identity _) (Hom.constant _ _ (store, input))))) := by
  have weakSafe : Safe (argument.weaken storeTy) Measure.Set.univ := Safe.rename _ _ argumentSafe
  have pairSafe := Safe.pair weakSafe (Safe.var (.head : Var (storeTy :: target) storeTy))
  have callSafe : Safe (Phrase.force (.app (.var (.tail targetAgain))
      (.pair (argument.weaken storeTy) (.var .head)))) Measure.Set.univ :=
    Safe.force (Safe.app (Safe.var _) pairSafe)
  have casesSafe : Safe
      (Phrase.sumCases (.var .head)
        (.ret (.pair (.inl .unit) (.var (.tail (.tail .head)))))
        (.ret (.pair (.inr (.projectFirst (.var .head))) (.projectSecond (.var .head)))) :
        Code (.sum .unit (.product answer storeTy) :: storeTy :: target) .prob
          (.product (.sum .unit answer) storeTy))
      Measure.Set.univ :=
    sumCases_safe (Safe.var _)
      (Safe.ret (Safe.pair (Safe.inl Safe.unit) (Safe.var _)))
      (Safe.ret (Safe.pair (Safe.inr (Safe.projectFirst (Safe.var _))) (Safe.projectSecond (Safe.var _))))
  refine (Safe.Meaning.bind_embed_everywhere _ _ safe callSafe casesSafe (store, input)).trans ?_
  have callEq : Safe.Meaning.meaning
      (.force (.app (.var (.tail targetAgain)) (.pair (argument.weaken storeTy) (.var .head))))
      callSafe (store, input) =
      (show Hom (Space.Types.space (.product state storeTy))
          (Space.Monad.laws .prob (Space.Types.space (.sum .unit (.product answer storeTy)))) from
        Space.Types.lookup targetAgain input)
        (Safe.Meaning.meaning argument argumentSafe input, store) := by
    rw [Safe.Values.force_apply _ callSafe (Safe.app (Safe.var _) pairSafe),
      Safe.Values.app_apply _ _ (Safe.app (Safe.var _) pairSafe) (Safe.var _) pairSafe,
      Safe.Values.var_apply,
      Safe.Rules.pair_apply _ _ pairSafe weakSafe (Safe.var _),
      Safe.Meaning.weaken argument argumentSafe weakSafe,
      Safe.Values.var_apply]
    rfl
  erw [callEq]
  rfl

theorem callRankAgain_cases_apply {answer : Ty} {target : Ctx}
    (store : (StoreSpace storeTy).Carrier) (input : (Space.Types.environment target).Carrier)
    (drawn : (Space.Types.space (.sum .unit (.product answer storeTy))).Carrier) :
    Space.Monad.Laws.embed .prob _
      (Safe.Meaning.meaning
        (Phrase.sumCases (.var .head)
          (.ret (.pair (.inl .unit) (.var (.tail (.tail .head)))))
          (.ret (.pair (.inr (.projectFirst (.var .head))) (.projectSecond (.var .head)))) :
          Code (.sum .unit (.product answer storeTy) :: storeTy :: target) .prob
            (.product (.sum .unit answer) storeTy))
        (sumCases_safe (Safe.var _)
          (Safe.ret (Safe.pair (Safe.inl Safe.unit) (Safe.var _)))
          (Safe.ret (Safe.pair (Safe.inr (Safe.projectFirst (Safe.var _)))
            (Safe.projectSecond (Safe.var _)))))
        (drawn, (store, input))) =
      match drawn with
      | .inl () => SFinite.pure _ ((Sum.inl (), store) :
          (Space.Types.space (.product (.sum .unit answer) storeTy)).Carrier)
      | .inr outcome => SFinite.pure _ ((Sum.inr outcome.1, outcome.2) :
          (Space.Types.space (.product (.sum .unit answer) storeTy)).Carrier) := by
  have leftPairSafe : Safe (Phrase.pair (.inl (right := answer) .unit) (.var (.tail (.tail .head))) :
      Val (.unit :: .sum .unit (.product answer storeTy) :: storeTy :: target) _) Measure.Set.univ :=
    Safe.pair (Safe.inl Safe.unit) (Safe.var _)
  have rightPairSafe : Safe (Phrase.pair (.inr (left := .unit) (.projectFirst (.var .head)))
      (.projectSecond (.var .head)) :
      Val (.product answer storeTy :: .sum .unit (.product answer storeTy) :: storeTy :: target) _)
      Measure.Set.univ :=
    Safe.pair (Safe.inr (Safe.projectFirst (Safe.var _))) (Safe.projectSecond (Safe.var _))
  have casesSafe := sumCases_safe
    (Safe.var (.head : Var (.sum .unit (.product answer storeTy) :: storeTy :: target) _))
    (Safe.ret leftPairSafe) (Safe.ret rightPairSafe)
  refine (congrArg (Space.Monad.Laws.embed .prob _).toFun
    (Safe.Meaning.sumCases_everywhere _ _ _ casesSafe (Safe.var _)
      (Safe.ret leftPairSafe) (Safe.ret rightPairSafe) (drawn, (store, input)))).trans ?_
  rw [Space.Operations.sumCases_apply, Safe.Values.var_apply]
  cases drawn with
  | inl u =>
      cases u
      change Space.Monad.Laws.embed .prob _
        (Safe.Meaning.meaning _ (Safe.ret leftPairSafe) ((), (Sum.inl (), (store, input)))) = _
      rw [ret_embed _ (Safe.ret leftPairSafe) leftPairSafe,
        Safe.Rules.pair_apply _ _ leftPairSafe (Safe.inl Safe.unit) (Safe.var _),
        Safe.Rules.inl_apply _ _ Safe.unit, Safe.Rules.unit_apply, Safe.Values.var_apply]
      rfl
  | inr outcome =>
      change Space.Monad.Laws.embed .prob _
        (Safe.Meaning.meaning _ (Safe.ret rightPairSafe) (outcome, (Sum.inr outcome, (store, input)))) = _
      rw [ret_embed _ (Safe.ret rightPairSafe) rightPairSafe,
        Safe.Rules.pair_apply _ _ rightPairSafe (Safe.inr (Safe.projectFirst (Safe.var _)))
          (Safe.projectSecond (Safe.var _)),
        Safe.Rules.inr_apply _ _ (Safe.projectFirst (Safe.var _)),
        Safe.Rules.projectFirst_apply _ _ (Safe.var _),
        Safe.Rules.projectSecond_apply _ _ (Safe.var _),
        Safe.Values.var_apply]
      rfl

theorem curriedRankAgain_apply {state answer : Ty}
    (handle : (Space.Types.space (RankAgainCarried storeTy state answer)).Carrier)
    (argVal : (Space.Types.space state).Carrier)
    (store : (StoreSpace storeTy).Carrier) :
    ((show Hom (Space.Types.space state)
        (Space.Types.space (.arrow storeTy (.thunk .prob (.product (.sum .unit answer) storeTy)))) from
      Safe.Meaning.meaning (curriedRankAgain (store := storeTy) (state := state) (answer := answer))
        curriedRankAgain_safe (handle, ())) argVal :
      Hom (StoreSpace storeTy)
        (Space.Monad.laws .prob (Space.Types.space (.product (.sum .unit answer) storeTy)))) store =
      Safe.Meaning.meaning
        (callRankAgain (store := storeTy) (target := [state, RankAgainCarried storeTy state answer])
          (.tail .head) (.var .head))
        (callRankAgain_safe (Safe.var _)) (store, (argVal, (handle, ()))) := by
  have innerSafe : Safe (Phrase.lam (.thunk
      (callRankAgain (store := storeTy) (target := [state, RankAgainCarried storeTy state answer])
        (.tail .head) (.var .head)))) Measure.Set.univ :=
    Safe.lam (Safe.thunk (callRankAgain_safe (Safe.var _)))
  have thunkSafe : Safe (Phrase.thunk
      (callRankAgain (store := storeTy) (target := [state, RankAgainCarried storeTy state answer])
        (.tail .head) (.var .head))) Measure.Set.univ :=
    Safe.thunk (callRankAgain_safe (Safe.var _))
  have step1 := Safe.Values.lam_apply _ curriedRankAgain_safe innerSafe (handle, ()) argVal
  have step2 := Safe.Values.lam_apply _ innerSafe thunkSafe (argVal, (handle, ())) store
  have step3 := Safe.Values.thunk_apply _ thunkSafe (callRankAgain_safe (Safe.var _))
    (store, (argVal, (handle, ())))
  exact (congrArg (fun f : Hom (StoreSpace storeTy) _ => f store) step1).trans (step2.trans step3)

theorem callRankAgain_eq_curried {state answer : Ty} {target : Ctx}
    (targetAgain : Var target (RankAgainCarried storeTy state answer))
    (argument : Val target state) (argumentSafe : Safe argument Measure.Set.univ)
    (safe : Safe (callRankAgain (store := storeTy) targetAgain argument) Measure.Set.univ)
    (store : (StoreSpace storeTy).Carrier) (input : (Space.Types.environment target).Carrier) :
    Safe.Meaning.meaning (callRankAgain (store := storeTy) targetAgain argument) safe (store, input) =
      ((show Hom (Space.Types.space state)
          (Space.Types.space (.arrow storeTy (.thunk .prob (.product (.sum .unit answer) storeTy)))) from
        Safe.Meaning.meaning (curriedRankAgain (store := storeTy) (state := state) (answer := answer))
          curriedRankAgain_safe (Space.Types.lookup targetAgain input, ()))
        (Safe.Meaning.meaning argument argumentSafe input) :
        Hom (StoreSpace storeTy)
          (Space.Monad.laws .prob (Space.Types.space (.product (.sum .unit answer) storeTy)))) store := by
  apply Space.Monad.Laws.embed_injective .prob _
  rw [curriedRankAgain_apply, callRankAgain_embed targetAgain argument argumentSafe safe store input,
    callRankAgain_embed (target := [state, RankAgainCarried storeTy state answer])
      (.tail .head) (.var .head) (Safe.var _) (callRankAgain_safe (Safe.var _))
      store (Safe.Meaning.meaning argument argumentSafe input, (Space.Types.lookup targetAgain input, ()))]
  have varEq : Safe.Meaning.meaning
      (Phrase.var (.head : Var [state, RankAgainCarried storeTy state answer] state))
      (Safe.var _)
      (Safe.Meaning.meaning argument argumentSafe input, (Space.Types.lookup targetAgain input, ())) =
      Safe.Meaning.meaning argument argumentSafe input :=
    Safe.Values.var_apply _ _ _
  have lookupEq : Space.Types.lookup
      (.tail .head : Var [state, RankAgainCarried storeTy state answer] (RankAgainCarried storeTy state answer))
      (Safe.Meaning.meaning argument argumentSafe input, (Space.Types.lookup targetAgain input, ())) =
      Space.Types.lookup targetAgain input := rfl
  rw [varEq, lookupEq]
  refine SFinite.bind_congr rfl fun drawn => ?_
  exact (callRankAgain_cases_apply store input drawn).trans
    (callRankAgain_cases_apply (target := [state, RankAgainCarried storeTy state answer]) store
      (Safe.Meaning.meaning argument argumentSafe input, (Space.Types.lookup targetAgain input, ()))
      drawn).symm

end RankStep


/-! ### The table's allocation -/

section Project

variable {target : Ctx}

theorem lowered_here (input : (Space.Types.environment base).Carrier) :
    lowered (Hole.here : Hole carried base (carried.table :: base) base) input = input :=
  Safe.Substitution.environment_ext _ _ fun boundVar =>
    Space.Traversal.lookup_assemble
      (fun {_} boundVar => Space.Types.lookup ((Hole.here : Hole carried base (carried.table :: base) base).lower boundVar))
      boundVar input

theorem projectFrom_safe {grade : Grade} {ty : Ty} {initial : Val target storeTy}
    {code : Code (storeTy :: target) grade (.product ty storeTy)}
    (initialSafe : Safe initial Measure.Set.univ) (codeSafe : Safe code Measure.Set.univ) :
    Safe (projectFrom initial code) Measure.Set.univ :=
  Safe.bind (Safe.ret initialSafe) (Fold.Rule.Fold.seq_safe codeSafe
    (Fold.Rule.Fold.unit_safe (Safe.projectFirst (Safe.var _))))

theorem projectFrom_embed {grade : Grade} {ty : Ty} {initial : Val target storeTy}
    {code : Code (storeTy :: target) grade (.product ty storeTy)}
    (initialSafe : Safe initial Measure.Set.univ) (codeSafe : Safe code Measure.Set.univ)
    (safe : Safe (projectFrom initial code) Measure.Set.univ)
    (input : (Space.Types.environment target).Carrier) :
    Space.Monad.Laws.embed grade (Space.Types.space ty) (Safe.Meaning.meaning (projectFrom initial code) safe input) =
      SFinite.bind (Space.Monad.Laws.embed grade (Space.Types.space (.product ty storeTy))
          (Safe.Meaning.meaning code codeSafe (Safe.Meaning.meaning initial initialSafe input, input)))
        (Hom.comp (SFinite.unit _) (Space.first _ _)) := by
  have firstSafe : Safe (Phrase.projectFirst (.var .head) :
      Val (.product ty storeTy :: storeTy :: target) ty) Measure.Set.univ :=
    Safe.projectFirst (Safe.var _)
  have pickSafe := Fold.Rule.Fold.unit_safe (grade := grade) firstSafe
  have innerSafe := Fold.Rule.Fold.seq_safe codeSafe pickSafe
  let start := Safe.Meaning.meaning initial initialSafe input
  refine (Safe.Meaning.bind_embed_everywhere _ _ safe (Safe.ret initialSafe) innerSafe input).trans ?_
  rw [ret_embed _ (Safe.ret initialSafe) initialSafe, SFinite.pure_bind]
  refine (Fold.Rule.Fold.seq_embed _ _ innerSafe codeSafe pickSafe (start, input)).trans ?_
  refine SFinite.bind_congr rfl fun point => ?_
  show Space.Monad.Laws.embed grade (Space.Types.space ty)
    (Safe.Meaning.meaning _ pickSafe (point, start, input)) = _
  rw [Fold.Rule.Fold.unit_embed _ pickSafe firstSafe, Safe.Rules.projectFirst_apply _ _ (Safe.var _),
    Safe.Values.var_apply]
  rfl

theorem project_safe {element : Ty} {grade : Grade} {ty : Ty}
    {code : Code (.list element :: target) grade (.product ty (.list element))}
    (codeSafe : Safe code Measure.Set.univ) : Safe (project code) Measure.Set.univ :=
  projectFrom_safe Safe.listNil codeSafe

/-- The projection runs the code from the empty store and keeps its value. -/
theorem project_embed {element : Ty} {grade : Grade} {ty : Ty}
    (code : Code (.list element :: target) grade (.product ty (.list element)))
    (codeSafe : Safe code Measure.Set.univ) (safe : Safe (project code) Measure.Set.univ)
    (input : (Space.Types.environment target).Carrier) :
    Space.Monad.Laws.embed grade (Space.Types.space ty) (Safe.Meaning.meaning (project code) safe input) =
      SFinite.bind (Space.Monad.Laws.embed grade (Space.Types.space (.product ty (.list element)))
          (Safe.Meaning.meaning code codeSafe
            (FirstOrder.List.encode (element := element) [], input)))
        (Hom.comp (SFinite.unit _) (Space.first _ _)) := by
  refine (projectFrom_embed Safe.listNil codeSafe safe input).trans ?_
  rw [Safe.Rules.listNil_apply]

end Project

end RePPL.Ch.Meaning.Memo.Translate.Sound
