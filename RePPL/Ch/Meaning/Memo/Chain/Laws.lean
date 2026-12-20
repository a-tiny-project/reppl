module

public import RePPL.Ch.Meaning.Memo.Chain
public import RePPL.Ch.Meaning.Memo.Cache
public import RePPL.Ch.Meaning.Fold.Laws
import RePPL.Ch.Meaning.Safe.Tactic
meta import Trust.Claim

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option autoImplicit false

/-!
# A memo table carried across a chain, on global meanings

`MemoChain.source` draws a memo table over the naturals, runs a chain of steps
that each read the table at one chosen key, and observes the final state with
the table. `MemoChain.target` draws no table before the chain: its state
carries a keyed cache, a hit returns the cached value, and a miss draws the
body at the key and appends the entry. After the chain the target draws the
table and observes it through the cache.

`MemoChain.memChain_law` proves that the two programs have one global
meaning, for any keys in any order. `MemoChain.Ready` asks each part to be
safe everywhere and the result to be first order. A miss is exact because
everything after it reads the table at the missed key only through the new
entry, so the table's value there can be drawn fresh (`lazyRead`). Each law
takes its parts' safety as its own arguments and cites the meaning laws: the
bind, return, case, renaming and substitution laws and the memo law
`mem_firstOrder`.
-/

namespace RePPL.Ch.HigherOrder

open Probability Probability.QuasiBorel

namespace MemoChain

open Meaning.Memo.Chain.MemoChain (chooseSubst bodySubst nextSubst tailSubst)

/-- Agreement of a renaming with an environment, variable by variable: split
the variable until each case holds by `rfl`. -/
local macro "agree" : tactic => `(tactic| repeat' first | rfl | cases ‹Syntax.Core.Var _ _›)

variable {context : Syntax.Core.Ctx} {input : Type} {aux result state observed : Syntax.Type.Ty}

/-- The parts the chain reads along `ys`, each safe everywhere, with a
first-order result for the memo law. -/
structure _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.Ready (m : Meaning.Memo.Chain.MemoChain context input aux result state observed)
    (ys : List input) : Prop where
  body : Meaning.Safe m.body Measure.Set.univ
  firstOrder : Syntax.FirstOrder result
  start : Meaning.Safe m.start Measure.Set.univ
  choose : ∀ y ∈ ys, Meaning.Safe (m.choose y) Measure.Set.univ
  next : ∀ y ∈ ys, Meaning.Safe (m.next y) Measure.Set.univ
  observe : Meaning.Safe m.observe Measure.Set.univ

theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.Ready.tail
    {m : Meaning.Memo.Chain.MemoChain context input aux result state observed} {y : input}
    {ys : List input} (ready : Meaning.Memo.Chain.MemoChain.Ready m (y :: ys)) :
    Meaning.Memo.Chain.MemoChain.Ready m ys :=
  ⟨ready.body, ready.firstOrder, ready.start,
    fun z member => ready.choose z (List.Mem.tail _ member),
    fun z member => ready.next z (List.Mem.tail _ member), ready.observe⟩

variable (m : Meaning.Memo.Chain.MemoChain context input aux result state observed)

theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.chooseImages :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (state :: context) ty),
      Meaning.Safe (chooseSubst (context := context) (state := state) (result := result) boundVar)
        Measure.Set.univ
  | _, .head => Meaning.Safe.projectFirst (Meaning.Safe.var _)
  | _, .tail _ => Meaning.Safe.var _

theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.bodyImages :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (.nat :: context) ty),
      Meaning.Safe
        (bodySubst (context := context) (aux := aux) (state := state) (result := result) boundVar)
        Measure.Set.univ
  | _, .head => Meaning.Safe.projectFirst (Meaning.Safe.var _)
  | _, .tail _ => Meaning.Safe.var _

theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.nextImages :
    ∀ {ty : Syntax.Type.Ty}
      (boundVar : Syntax.Core.Var (result :: .product .nat aux :: state :: context) ty),
      Meaning.Safe
        (nextSubst (context := context) (aux := aux) (state := state) (result := result) boundVar)
        Measure.Set.univ
  | _, .head => Meaning.Safe.projectFirst (Meaning.Safe.var _)
  | _, .tail .head => Meaning.Safe.var _
  | _, .tail (.tail .head) => Meaning.Safe.projectFirst (Meaning.Safe.var _)
  | _, .tail (.tail (.tail _)) => Meaning.Safe.var _

theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.tailImages :
    ∀ {ty : Syntax.Type.Ty}
      (boundVar : Syntax.Core.Var (state :: .arrow .nat result :: context) ty),
      Meaning.Safe (tailSubst (context := context) (state := state) (result := result) boundVar)
        Measure.Set.univ
  | _, .head => Meaning.Safe.projectFirst (Meaning.Safe.var _)
  | _, .tail .head =>
      Meaning.Memo.Cache.overlayAt_safe (Meaning.Safe.projectSecond (Meaning.Safe.var _))
        (Meaning.Safe.var _)
  | _, .tail (.tail _) => Meaning.Safe.var _

theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.sourceRead_safe {y : input}
    (nextSafe : Meaning.Safe (m.next y) Measure.Set.univ) :
    Meaning.Safe (m.sourceRead y) Measure.Set.univ :=
  Meaning.Safe.bind
    (Meaning.Safe.ret
      (Meaning.Safe.app (Meaning.Safe.var _) (Meaning.Safe.projectFirst (Meaning.Safe.var _))))
    (Meaning.Safe.rename _ _ nextSafe)

theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.sourceStep_safe {y : input}
    (chooseSafe : Meaning.Safe (m.choose y) Measure.Set.univ)
    (nextSafe : Meaning.Safe (m.next y) Measure.Set.univ) :
    Meaning.Safe (m.sourceStep y) Measure.Set.univ :=
  Meaning.Safe.bind (Meaning.Safe.rename _ _ chooseSafe)
    (Meaning.Memo.Chain.MemoChain.sourceRead_safe m nextSafe)

/-- The miss branch of a read, safe everywhere when the body is. -/
theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.readMiss_safe
    (bodySafe : Meaning.Safe m.body Measure.Set.univ) :
    Meaning.Safe
      (Syntax.Core.Phrase.bind (left := .prob) (right := .prob) (m.body.subst bodySubst)
        (.ret (.pair (.var .head)
          (Meaning.FirstOrder.MemoCache.appendAt
            (.projectSecond (.var (.tail (.tail (.tail .head)))))
            (.pair (.projectFirst (.var (.tail (.tail .head)))) (.var .head))))) :
        Syntax.Core.Code
          (.unit :: .product .nat aux :: Meaning.Memo.Chain.Carried state result :: context) .prob
          (.product result (Meaning.FirstOrder.MemoCache.cacheTy result)))
      Measure.Set.univ :=
  Meaning.Safe.bind (Meaning.Safe.subst _ _ Meaning.Memo.Chain.MemoChain.bodyImages bodySafe)
    (Meaning.Safe.ret (Meaning.Safe.pair (Meaning.Safe.var _)
      (Meaning.Memo.Cache.appendAt_safe (Meaning.Safe.projectSecond (Meaning.Safe.var _))
        (Meaning.Safe.pair (Meaning.Safe.projectFirst (Meaning.Safe.var _)) (Meaning.Safe.var _)))))

theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.targetRead_safe
    (bodySafe : Meaning.Safe m.body Measure.Set.univ) :
    Meaning.Safe m.targetRead Measure.Set.univ :=
  Meaning.Fold.Laws.sumCases_safe_everywhere
    (Meaning.Memo.Cache.lookupAt_safe (Meaning.Safe.projectFirst (Meaning.Safe.var _))
      (Meaning.Safe.projectSecond (Meaning.Safe.var _)))
    (Meaning.Safe.ret
      (Meaning.Safe.pair (Meaning.Safe.var _) (Meaning.Safe.projectSecond (Meaning.Safe.var _))))
    (Meaning.Memo.Chain.MemoChain.readMiss_safe m bodySafe)

theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.targetCont_safe {y : input}
    (nextSafe : Meaning.Safe (m.next y) Measure.Set.univ) :
    Meaning.Safe (m.targetCont y) Measure.Set.univ :=
  Meaning.Safe.bind (Meaning.Safe.subst _ _ Meaning.Memo.Chain.MemoChain.nextImages nextSafe)
    (Meaning.Safe.ret
      (Meaning.Safe.pair (Meaning.Safe.var _) (Meaning.Safe.projectSecond (Meaning.Safe.var _))))

theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.targetStep_safe {y : input}
    (bodySafe : Meaning.Safe m.body Measure.Set.univ)
    (chooseSafe : Meaning.Safe (m.choose y) Measure.Set.univ)
    (nextSafe : Meaning.Safe (m.next y) Measure.Set.univ) :
    Meaning.Safe (m.targetStep y) Measure.Set.univ :=
  Meaning.Safe.bind (Meaning.Safe.subst _ _ Meaning.Memo.Chain.MemoChain.chooseImages chooseSafe)
    (Meaning.Safe.bind (Meaning.Memo.Chain.MemoChain.targetRead_safe m bodySafe)
      (Meaning.Memo.Chain.MemoChain.targetCont_safe m nextSafe))

variable {m}

/-- The table is safe everywhere at a first-order result. -/
theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.table_safe {ys : List input}
    (ready : Meaning.Memo.Chain.MemoChain.Ready m ys) :
    Meaning.Safe (Syntax.Core.Code.mem .nat m.body) Measure.Set.univ :=
  Meaning.Safe.mem_firstOrder .nat ready.body ready.firstOrder

theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.sourceSteps_safe {ys : List input}
    (ready : Meaning.Memo.Chain.MemoChain.Ready m ys) :
    ∀ y ∈ ys, Meaning.Safe (m.sourceStep y) Measure.Set.univ :=
  fun y member =>
    Meaning.Memo.Chain.MemoChain.sourceStep_safe m (ready.choose y member) (ready.next y member)

theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.sourceChain_safe {ys : List input}
    (ready : Meaning.Memo.Chain.MemoChain.Ready m ys) :
    Meaning.Safe (Meaning.FirstOrder.MemoCache.chainCode m.sourceStep ys (m.start.weaken _))
      Measure.Set.univ :=
  Meaning.Memo.Cache.chainCode_safe m.sourceStep ys _ (Meaning.Safe.rename _ _ ready.start)
    (Meaning.Memo.Chain.MemoChain.sourceSteps_safe ready)

theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.source_safe {ys : List input}
    (ready : Meaning.Memo.Chain.MemoChain.Ready m ys) :
    Meaning.Safe (m.source ys) Measure.Set.univ :=
  Meaning.Safe.bind (Meaning.Memo.Chain.MemoChain.table_safe ready)
    (Meaning.Safe.bind (Meaning.Memo.Chain.MemoChain.sourceChain_safe ready)
      (Meaning.Safe.ret ready.observe))

theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.targetStart_safe {ys : List input}
    (ready : Meaning.Memo.Chain.MemoChain.Ready m ys) :
    Meaning.Safe m.targetStart Measure.Set.univ :=
  Meaning.Safe.bind ready.start
    (Meaning.Safe.ret (Meaning.Safe.pair (Meaning.Safe.var _) Meaning.Safe.listNil))

theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.targetTail_safe {ys : List input}
    (ready : Meaning.Memo.Chain.MemoChain.Ready m ys) :
    Meaning.Safe m.targetTail Measure.Set.univ :=
  Meaning.Safe.bind (Meaning.Safe.rename _ _ (Meaning.Memo.Chain.MemoChain.table_safe ready))
    (Meaning.Safe.ret
      (Meaning.Safe.subst _ _ Meaning.Memo.Chain.MemoChain.tailImages ready.observe))

theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.steps_safe {ys : List input}
    (ready : Meaning.Memo.Chain.MemoChain.Ready m ys) :
    ∀ y ∈ ys, Meaning.Safe (m.targetStep y) Measure.Set.univ :=
  fun y member =>
    Meaning.Memo.Chain.MemoChain.targetStep_safe m ready.body (ready.choose y member)
      (ready.next y member)

theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.targetChain_safe {ys : List input}
    (ready : Meaning.Memo.Chain.MemoChain.Ready m ys) :
    Meaning.Safe (Meaning.FirstOrder.MemoCache.chainCode m.targetStep ys m.targetStart)
      Measure.Set.univ :=
  Meaning.Memo.Cache.chainCode_safe m.targetStep ys _
    (Meaning.Memo.Chain.MemoChain.targetStart_safe ready)
    (Meaning.Memo.Chain.MemoChain.steps_safe ready)

theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.target_safe {ys : List input}
    (ready : Meaning.Memo.Chain.MemoChain.Ready m ys) :
    Meaning.Safe (m.target ys) Measure.Set.univ :=
  Meaning.Safe.bind (Meaning.Memo.Chain.MemoChain.targetChain_safe ready)
    (Meaning.Memo.Chain.MemoChain.targetTail_safe ready)

/-! ### Semantics of one step -/

/-- The source steps after the table is drawn, observing at the end. -/
noncomputable def _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.sourceRun {ys : List input}
    (ready : Meaning.Memo.Chain.MemoChain.Ready m ys) :
    Hom (Meaning.Space.Types.environment (state :: .arrow .nat result :: context))
      (SFinite.object (Meaning.Space.Types.space observed)) :=
  Meaning.Memo.Cache.chainRun (grade := .prob) m.sourceStep (Syntax.Core.Phrase.ret m.observe)
    (Meaning.Safe.ret ready.observe) ys (Meaning.Memo.Chain.MemoChain.sourceSteps_safe ready)

/-- The target steps followed by a tail. -/
noncomputable def _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.targetRun {ys : List input}
    (ready : Meaning.Memo.Chain.MemoChain.Ready m ys) {grade : Syntax.Type.Grade}
    (tail : Syntax.Core.Code (Meaning.Memo.Chain.Carried state result :: context) grade observed)
    (tailSafe : Meaning.Safe tail Measure.Set.univ) :
    Hom (Meaning.Space.Types.environment (Meaning.Memo.Chain.Carried state result :: context))
      (SFinite.object (Meaning.Space.Types.space observed)) :=
  Meaning.Memo.Cache.chainRun m.targetStep tail tailSafe ys
    (Meaning.Memo.Chain.MemoChain.steps_safe ready)

/-- The source's state and context when the target holds a state and a cache,
as a morphism of the table. -/
noncomputable def _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.sourceAt
    (s : (Meaning.Space.Types.space state).Carrier) (c : Meaning.FirstOrder.MemoCache.Cache result)
    (x : (Meaning.Space.Types.environment context).Carrier) :
    Hom (Meaning.Space.Types.space (.arrow .nat result))
      (Meaning.Space.Types.environment (state :: .arrow .nat result :: context)) :=
  Space.pair (Hom.constant _ _ s)
    (Space.pair
      (Meaning.Memo.Cache.overlayHom
        (Hom.constant _ _ (Meaning.FirstOrder.List.encode (element := .product .nat result) c))
        (Hom.identity _))
      (Hom.constant _ _ x))

/-- One source step at a state, table and context, followed by a kernel of
the new state: the choice, then the step at the table's value at the chosen
key, then the kernel. -/
theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.sourceStep_bind {y : input}
    (chooseSafe : Meaning.Safe (m.choose y) Measure.Set.univ)
    (nextSafe : Meaning.Safe (m.next y) Measure.Set.univ) {codomain : Space SFinite.realSource}
    (s : (Meaning.Space.Types.space state).Carrier)
    (t : (Meaning.Space.Types.space (.arrow .nat result)).Carrier)
    (x : (Meaning.Space.Types.environment context).Carrier)
    (after : Hom (Meaning.Space.Types.space state) (SFinite.object codomain))
    (kernel : Hom (Meaning.Space.Types.space (.product .nat aux)) (SFinite.object codomain))
    (spec : ∀ ka,
      kernel ka =
        SFinite.bind (Meaning.Safe.Meaning.meaning (m.next y) nextSafe (t ka.1, (ka, (s, x))))
          after) :
    SFinite.bind
        (Meaning.Space.Monad.Laws.embed .sfin (Meaning.Space.Types.space state)
          (Meaning.Safe.Meaning.meaning (m.sourceStep y)
            (Meaning.Memo.Chain.MemoChain.sourceStep_safe m chooseSafe nextSafe) (s, (t, x))))
        after =
      SFinite.bind (Meaning.Safe.Meaning.meaning (m.choose y) chooseSafe (s, x)) kernel := by
  rw [show Meaning.Space.Monad.Laws.embed .sfin (Meaning.Space.Types.space state)
        (Meaning.Safe.Meaning.meaning (m.sourceStep y)
          (Meaning.Memo.Chain.MemoChain.sourceStep_safe m chooseSafe nextSafe) (s, (t, x))) = _
      from Meaning.Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .sfin) _
        (m.sourceRead y) (Meaning.Memo.Chain.MemoChain.sourceStep_safe m chooseSafe nextSafe)
        (Meaning.Safe.rename _ _ chooseSafe)
        (Meaning.Memo.Chain.MemoChain.sourceRead_safe m nextSafe) (s, (t, x)),
    SFinite.bind_assoc]
  refine SFinite.bind_congr
    (Meaning.Safe.Meaning.rename_at (m.choose y) chooseSafe
      (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken _)) _ (s, (t, x)) (s, x)
      fun boundVar => by cases boundVar <;> rfl)
    fun ka => ?_
  rw [spec]
  have readSafe : Meaning.Safe
      (Syntax.Core.Phrase.ret (.app (.var (.tail (.tail .head))) (.projectFirst (.var .head))) :
        Syntax.Core.Code (.product .nat aux :: state :: .arrow .nat result :: context) .prob result)
      Measure.Set.univ :=
    Meaning.Safe.ret
      (Meaning.Safe.app (Meaning.Safe.var _) (Meaning.Safe.projectFirst (Meaning.Safe.var _)))
  refine (congrArg (SFinite.bind · _)
      (Meaning.Safe.Meaning.bind_embed_everywhere (left := .prob) (right := .sfin)
        (.ret (.app (.var (.tail (.tail .head))) (.projectFirst (.var .head))))
        ((m.next y).rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.lift
          (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken _)))))
        (Meaning.Memo.Chain.MemoChain.sourceRead_safe m nextSafe) readSafe
        (Meaning.Safe.rename _ _ nextSafe) (ka, (s, (t, x))))).trans
    ((SFinite.bind_assoc _ _ _).trans ?_)
  rw [Meaning.Fold.Laws.ret_everywhere, Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
  simp (disch := safe) only [meaning_simps]
  refine SFinite.bind_congr
    (Meaning.Safe.Meaning.rename_at (m.next y) nextSafe
      (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.lift
        (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken _))))
      _ _ _ fun _ => by agree)
    fun _ => rfl

variable (m)

theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.chooseAgreement
    (s : (Meaning.Space.Types.space state).Carrier) (c : Meaning.FirstOrder.MemoCache.Cache result)
    (x : (Meaning.Space.Types.environment context).Carrier) :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (state :: context) ty),
      Meaning.Safe.Meaning.meaning (chooseSubst boundVar)
          (Meaning.Memo.Chain.MemoChain.chooseImages boundVar)
          ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x) =
        Meaning.Space.Types.lookup boundVar (s, x)
  | _, .head =>
      ((Meaning.Safe.Rules.projectFirst_apply _ _ (Meaning.Safe.var _) _).trans
          (congrArg Prod.fst (Meaning.Safe.Values.var_apply _ _ _))).trans
        rfl
  | _, .tail _ => Meaning.Safe.Values.var_apply _ _ _

theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.bodyAgreement
    (ka : (Meaning.Space.Types.space (.product .nat aux)).Carrier)
    (s : (Meaning.Space.Types.space state).Carrier) (c : Meaning.FirstOrder.MemoCache.Cache result)
    (x : (Meaning.Space.Types.environment context).Carrier) :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (.nat :: context) ty),
      Meaning.Safe.Meaning.meaning (bodySubst boundVar)
          (Meaning.Memo.Chain.MemoChain.bodyImages boundVar)
          ((),
            (ka, ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x))) =
        Meaning.Space.Types.lookup boundVar (ka.1, x)
  | _, .head =>
      (Meaning.Safe.Rules.projectFirst_apply _ _ (Meaning.Safe.var _) _).trans
        (congrArg Prod.fst (Meaning.Safe.Values.var_apply _ _ _))
  | _, .tail _ => Meaning.Safe.Values.var_apply _ _ _

theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.nextAgreement
    (vc : (Meaning.Space.Types.space
      (.product result (Meaning.FirstOrder.MemoCache.cacheTy result))).Carrier)
    (ka : (Meaning.Space.Types.space (.product .nat aux)).Carrier)
    (s : (Meaning.Space.Types.space state).Carrier) (c : Meaning.FirstOrder.MemoCache.Cache result)
    (x : (Meaning.Space.Types.environment context).Carrier) :
    ∀ {ty : Syntax.Type.Ty}
      (boundVar : Syntax.Core.Var (result :: .product .nat aux :: state :: context) ty),
      Meaning.Safe.Meaning.meaning (nextSubst boundVar)
          (Meaning.Memo.Chain.MemoChain.nextImages boundVar)
          (vc,
            (ka, ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x))) =
        Meaning.Space.Types.lookup boundVar (vc.1, (ka, (s, x)))
  | _, .head =>
      (Meaning.Safe.Rules.projectFirst_apply _ _ (Meaning.Safe.var _) _).trans
        (congrArg Prod.fst (Meaning.Safe.Values.var_apply _ _ _))
  | _, .tail .head => Meaning.Safe.Values.var_apply _ _ _
  | _, .tail (.tail .head) =>
      ((Meaning.Safe.Rules.projectFirst_apply _ _ (Meaning.Safe.var _) _).trans
          (congrArg Prod.fst (Meaning.Safe.Values.var_apply _ _ _))).trans
        rfl
  | _, .tail (.tail (.tail _)) => Meaning.Safe.Values.var_apply _ _ _

theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.tailAgreement
    (s : (Meaning.Space.Types.space state).Carrier) (c : Meaning.FirstOrder.MemoCache.Cache result)
    (x : (Meaning.Space.Types.environment context).Carrier)
    (t : (Meaning.Space.Types.space (.arrow .nat result)).Carrier) :
    ∀ {ty : Syntax.Type.Ty}
      (boundVar : Syntax.Core.Var (state :: .arrow .nat result :: context) ty),
      Meaning.Safe.Meaning.meaning (tailSubst boundVar)
          (Meaning.Memo.Chain.MemoChain.tailImages boundVar)
          (t, ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x)) =
        Meaning.Space.Types.lookup boundVar (s, (Meaning.Memo.Cache.overlay c t, x))
  | _, .head =>
      ((Meaning.Safe.Rules.projectFirst_apply _ _ (Meaning.Safe.var _) _).trans
          (congrArg Prod.fst (Meaning.Safe.Values.var_apply _ _ _))).trans
        rfl
  | _, .tail .head =>
      (Meaning.Memo.Cache.overlayAt_eq _ _ _ (Meaning.Safe.projectSecond (Meaning.Safe.var _))
          (Meaning.Safe.var _) _).trans
        (by simp (disch := safe) only [meaning_simps, Meaning.FirstOrder.List.decode_encode])
  | _, .tail (.tail _) => Meaning.Safe.Values.var_apply _ _ _

/-- The read is a case on the cache's lookup of the chosen key. -/
theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.targetRead_apply
    (bodySafe : Meaning.Safe m.body Measure.Set.univ)
    (ka : (Meaning.Space.Types.space (.product .nat aux)).Carrier)
    (s : (Meaning.Space.Types.space state).Carrier) (c : Meaning.FirstOrder.MemoCache.Cache result)
    (x : (Meaning.Space.Types.environment context).Carrier) :
    Meaning.Safe.Meaning.meaning m.targetRead
        (Meaning.Memo.Chain.MemoChain.targetRead_safe m bodySafe)
        (ka, ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x)) =
      Sum.elim
        (fun held =>
          Meaning.Space.Monad.Laws.unit .prob _
            ((held, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)) :
              (Meaning.Space.Types.space
                (.product result (Meaning.FirstOrder.MemoCache.cacheTy result))).Carrier))
        (fun empty =>
          Meaning.Safe.Meaning.meaning _ (Meaning.Memo.Chain.MemoChain.readMiss_safe m bodySafe)
            (empty,
              (ka, ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x))))
        (Meaning.FirstOrder.MemoCache.cacheRead c ka.1) := by
  have read : Meaning.Safe.Meaning.meaning
        (Meaning.FirstOrder.MemoCache.lookupAt (.projectFirst (.var .head))
          (.projectSecond (.var (.tail .head))) :
          Syntax.Core.Val (.product .nat aux :: Meaning.Memo.Chain.Carried state result :: context)
            (.sum result .unit))
        (Meaning.Memo.Cache.lookupAt_safe (Meaning.Safe.projectFirst (Meaning.Safe.var _))
          (Meaning.Safe.projectSecond (Meaning.Safe.var _)))
        (ka, ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x)) =
      Meaning.FirstOrder.MemoCache.cacheRead c ka.1 :=
    (Meaning.Memo.Cache.lookupAt_apply _ _ _ (Meaning.Safe.projectFirst (Meaning.Safe.var _))
        (Meaning.Safe.projectSecond (Meaning.Safe.var _)) _).trans
      (by simp (disch := safe) only [meaning_simps, Meaning.FirstOrder.List.decode_encode]; rfl)
  refine (Meaning.Safe.Meaning.sumCases_everywhere _ _ _
      (Meaning.Memo.Chain.MemoChain.targetRead_safe m bodySafe)
      (Meaning.Memo.Cache.lookupAt_safe (Meaning.Safe.projectFirst (Meaning.Safe.var _))
        (Meaning.Safe.projectSecond (Meaning.Safe.var _)))
      (Meaning.Safe.ret
        (Meaning.Safe.pair (Meaning.Safe.var _) (Meaning.Safe.projectSecond (Meaning.Safe.var _))))
      (Meaning.Memo.Chain.MemoChain.readMiss_safe m bodySafe)
      (ka, ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x))).trans
    ?_
  rw [Meaning.Space.Operations.sumCases_apply, read]
  cases Meaning.FirstOrder.MemoCache.cacheRead c ka.1 with
  | inl held => simp (disch := safe) only [meaning_simps]; rfl
  | inr empty => rfl

/-- On a hit the read returns the cached value and leaves the cache. -/
theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.targetRead_hit
    (bodySafe : Meaning.Safe m.body Measure.Set.univ)
    (ka : (Meaning.Space.Types.space (.product .nat aux)).Carrier)
    (s : (Meaning.Space.Types.space state).Carrier) (c : Meaning.FirstOrder.MemoCache.Cache result)
    (x : (Meaning.Space.Types.environment context).Carrier)
    {held : (Meaning.Space.Types.space result).Carrier}
    (hit : Meaning.FirstOrder.MemoCache.cacheRead c ka.1 = .inl held) :
    Meaning.Space.Monad.Laws.embed .prob
        (Meaning.Space.Types.space (.product result (Meaning.FirstOrder.MemoCache.cacheTy result)))
        (Meaning.Safe.Meaning.meaning m.targetRead
          (Meaning.Memo.Chain.MemoChain.targetRead_safe m bodySafe)
          (ka, ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x))) =
      SFinite.pure _
        (held, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)) := by
  rw [Meaning.Memo.Chain.MemoChain.targetRead_apply m bodySafe, hit]
  exact Meaning.Space.Laws.embed_unit .prob _

/-- On a miss the read draws the body at the key and appends the entry. -/
theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.targetRead_miss
    (bodySafe : Meaning.Safe m.body Measure.Set.univ)
    (ka : (Meaning.Space.Types.space (.product .nat aux)).Carrier)
    (s : (Meaning.Space.Types.space state).Carrier) (c : Meaning.FirstOrder.MemoCache.Cache result)
    (x : (Meaning.Space.Types.environment context).Carrier)
    (miss : Meaning.FirstOrder.MemoCache.cacheRead c ka.1 = .inr ()) :
    Meaning.Space.Monad.Laws.embed .prob
        (Meaning.Space.Types.space (.product result (Meaning.FirstOrder.MemoCache.cacheTy result)))
        (Meaning.Safe.Meaning.meaning m.targetRead
          (Meaning.Memo.Chain.MemoChain.targetRead_safe m bodySafe)
          (ka, ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x))) =
      SFinite.bind
        (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space result)
          (Meaning.Safe.Meaning.meaning m.body bodySafe (ka.1, x)))
        (Hom.comp (SFinite.unit _)
          (Space.pair (Hom.identity _) (Meaning.Memo.Cache.appendHom c ka.1))) := by
  rw [Meaning.Memo.Chain.MemoChain.targetRead_apply m bodySafe, miss, Sum.elim_inr]
  have substituted := Meaning.Safe.subst m.body
    (bodySubst (context := context) (aux := aux) (state := state) (result := result))
    Meaning.Memo.Chain.MemoChain.bodyImages bodySafe
  have returned : Meaning.Safe
      (Syntax.Core.Phrase.ret (.pair (.var .head)
        (Meaning.FirstOrder.MemoCache.appendAt (.projectSecond (.var (.tail (.tail (.tail .head)))))
          (.pair (.projectFirst (.var (.tail (.tail .head)))) (.var .head)))) :
        Syntax.Core.Code
          (result ::
            .unit ::
            .product .nat aux ::
            Meaning.Memo.Chain.Carried state result ::
            context)
          .prob (.product result (Meaning.FirstOrder.MemoCache.cacheTy result)))
      Measure.Set.univ :=
    Meaning.Safe.ret (Meaning.Safe.pair (Meaning.Safe.var _)
      (Meaning.Memo.Cache.appendAt_safe (Meaning.Safe.projectSecond (Meaning.Safe.var _))
        (Meaning.Safe.pair (Meaning.Safe.projectFirst (Meaning.Safe.var _)) (Meaning.Safe.var _))))
  refine (Meaning.Safe.Meaning.bind_embed_everywhere (left := .prob) (right := .prob)
      (m.body.subst bodySubst) _ (Meaning.Memo.Chain.MemoChain.readMiss_safe m bodySafe) substituted
      returned _).trans
    (SFinite.bind_congr
      (congrArg (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space result))
        (Meaning.Safe.Meaning.subst_at m.body bodySafe bodySubst
          Meaning.Memo.Chain.MemoChain.bodyImages substituted _ (ka.1, x)
          (Meaning.Memo.Chain.MemoChain.bodyAgreement ka s c x)))
      fun v => ?_)
  have append : Meaning.Safe.Meaning.meaning
        (Meaning.FirstOrder.MemoCache.appendAt (.projectSecond (.var (.tail (.tail (.tail .head)))))
          (.pair (.projectFirst (.var (.tail (.tail .head)))) (.var .head)) :
          Syntax.Core.Val
            (result ::
              .unit ::
              .product .nat aux ::
              Meaning.Memo.Chain.Carried state result ::
              context)
            (Meaning.FirstOrder.MemoCache.cacheTy result))
        (Meaning.Memo.Cache.appendAt_safe (Meaning.Safe.projectSecond (Meaning.Safe.var _))
          (Meaning.Safe.pair (Meaning.Safe.projectFirst (Meaning.Safe.var _)) (Meaning.Safe.var _)))
        (v,
          ((),
            (ka, ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x)))) =
      Meaning.Memo.Cache.appendHom c ka.1 v :=
    (Meaning.Safe.Values.appendAt_apply
        (context := result ::
          .unit ::
          .product .nat aux ::
          Meaning.Memo.Chain.Carried state result ::
          context)
        (.projectSecond (.var (.tail (.tail (.tail .head)))))
        (.pair (.projectFirst (.var (.tail (.tail .head)))) (.var .head)) _
        (Meaning.Safe.projectSecond (Meaning.Safe.var _))
        (Meaning.Safe.pair (Meaning.Safe.projectFirst (Meaning.Safe.var _)) (Meaning.Safe.var _))
        _).trans
      (by
        simp (disch := safe) only [meaning_simps, Meaning.FirstOrder.List.decode_encode]
        exact (Meaning.Memo.Cache.appendHom_apply c ka.1 v).symm)
  refine (congrArg (Meaning.Space.Monad.Laws.embed .prob _)
      (Meaning.Fold.Laws.ret_everywhere _ _ _)).trans
    ?_
  rw [Meaning.Safe.Rules.pair_apply _ _ _ (Meaning.Safe.var _)
      (Meaning.Memo.Cache.appendAt_safe (Meaning.Safe.projectSecond (Meaning.Safe.var _))
        (Meaning.Safe.pair (Meaning.Safe.projectFirst (Meaning.Safe.var _)) (Meaning.Safe.var _))),
    Meaning.Safe.Values.var_apply]
  exact (Meaning.Space.Laws.embed_unit .prob _).trans (congrArg
    (fun cache : (Meaning.Space.Types.space (Meaning.FirstOrder.MemoCache.cacheTy result)).Carrier =>
      SFinite.pure
        (Meaning.Space.Types.space (.product result (Meaning.FirstOrder.MemoCache.cacheTy result)))
        ((v, cache) : (Meaning.Space.Types.space
          (.product result (Meaning.FirstOrder.MemoCache.cacheTy result))).Carrier))
    append)

/-- The continuation after the read, at the value read and the cache it
leaves: the step's continuation, then the carried pair. -/
theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.targetCont_bind {y : input}
    (nextSafe : Meaning.Safe (m.next y) Measure.Set.univ) {codomain : Space SFinite.realSource}
    (after : Hom (Meaning.Space.Types.space (Meaning.Memo.Chain.Carried state result))
      (SFinite.object codomain))
    (s : (Meaning.Space.Types.space state).Carrier) (c : Meaning.FirstOrder.MemoCache.Cache result)
    (x : (Meaning.Space.Types.environment context).Carrier)
    (ka : (Meaning.Space.Types.space (.product .nat aux)).Carrier)
    (vc : (Meaning.Space.Types.space
      (.product result (Meaning.FirstOrder.MemoCache.cacheTy result))).Carrier) :
    SFinite.bind
        (Meaning.Space.Monad.Laws.embed (Syntax.Type.Grade.join .sfin .prob)
          (Meaning.Space.Types.space (Meaning.Memo.Chain.Carried state result))
          (Meaning.Safe.Meaning.meaning (m.targetCont y)
            (Meaning.Memo.Chain.MemoChain.targetCont_safe m nextSafe)
            (vc,
              (ka,
                ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x)))))
        after =
      SFinite.bind (Meaning.Safe.Meaning.meaning (m.next y) nextSafe (vc.1, (ka, (s, x))))
        (Hom.comp after (Space.pair (Hom.identity _) (Hom.constant _ _ vc.2))) := by
  have substituted := Meaning.Safe.subst (m.next y)
    (nextSubst (context := context) (aux := aux) (state := state) (result := result))
    Meaning.Memo.Chain.MemoChain.nextImages nextSafe
  refine (congrArg (SFinite.bind · _)
      (Meaning.Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .prob)
        ((m.next y).subst nextSubst)
        (.ret (.pair (.var .head) (.projectSecond (.var (.tail .head)))))
        (Meaning.Memo.Chain.MemoChain.targetCont_safe m nextSafe) substituted
        (Meaning.Safe.ret (Meaning.Safe.pair (Meaning.Safe.var _)
          (Meaning.Safe.projectSecond (Meaning.Safe.var _))))
        (vc,
          (ka,
            ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x))))).trans
    ((SFinite.bind_assoc _ _ _).trans ?_)
  refine SFinite.bind_congr
    (Meaning.Safe.Meaning.subst_at (m.next y) nextSafe nextSubst
      Meaning.Memo.Chain.MemoChain.nextImages substituted _ _
      (Meaning.Memo.Chain.MemoChain.nextAgreement vc ka s c x))
    fun point => (Meaning.Fold.Laws.extend_ret_apply _ _ _ _ point).trans ?_
  simp (disch := safe) only [meaning_simps]
  rfl

variable {m}

/-- One target step is concentrated on a predicate when, at the choices its
choice is concentrated on, its continuation is, with the cache stepped there. -/
theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.targetStep_concentrated
    (bodySafe : Meaning.Safe m.body Measure.Set.univ) (y : input)
    (chooseSafe : Meaning.Safe (m.choose y) Measure.Set.univ)
    (nextSafe : Meaning.Safe (m.next y) Measure.Set.univ)
    (stepSafe : Meaning.Safe (m.targetStep y) Measure.Set.univ)
    (s : (Meaning.Space.Types.space state).Carrier) (c : Meaning.FirstOrder.MemoCache.Cache result)
    (x : (Meaning.Space.Types.environment context).Carrier)
    {good : (Meaning.Space.Types.space (.product .nat aux)).Carrier → Prop}
    {after : (Meaning.Space.Types.space (Meaning.Memo.Chain.Carried state result)).Carrier → Prop}
    (chosen : SFinite.Concentrated (Meaning.Safe.Meaning.meaning (m.choose y) chooseSafe (s, x))
      good)
    (continues : ∀ ka value,
      good ka →
        SFinite.Concentrated
          (Meaning.Safe.Meaning.meaning (m.next y) nextSafe (value, (ka, (s, x)))) fun next =>
            after (next,
              (Meaning.FirstOrder.List.encode (element := .product .nat result)
                (Meaning.FirstOrder.MemoCache.cacheStep c ka.1 value)))) :
    SFinite.Concentrated
      (Meaning.Safe.Meaning.meaning (m.targetStep y) stepSafe
        ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x))
      after := by
  have substituted := Meaning.Safe.subst (m.choose y)
    (chooseSubst (context := context) (state := state) (result := result))
    Meaning.Memo.Chain.MemoChain.chooseImages chooseSafe
  have inner := Meaning.Safe.bind (Meaning.Memo.Chain.MemoChain.targetRead_safe m bodySafe)
    (Meaning.Memo.Chain.MemoChain.targetCont_safe m nextSafe)
  rw [show Meaning.Safe.Meaning.meaning (m.targetStep y) stepSafe
        ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x) = _
      from (Meaning.Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .sfin)
          ((m.choose y).subst chooseSubst)
          (Syntax.Core.Phrase.bind (left := .prob) (right := .sfin) m.targetRead (m.targetCont y))
          stepSafe substituted inner
          ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x)).trans
        (congrArg (SFinite.bind · _)
          (Meaning.Safe.Meaning.subst_at (m.choose y) chooseSafe chooseSubst
            Meaning.Memo.Chain.MemoChain.chooseImages substituted _ (s, x)
            (Meaning.Memo.Chain.MemoChain.chooseAgreement s c x)))]
  intro _ first second agree
  refine SFinite.concentrated_bind_on _ _ ?_ first second agree
  intro _ first second agree
  refine chosen first second fun ka here => agree ka ?_
  have rest : ∀ value kept,
      kept =
          (Meaning.FirstOrder.List.encode (element := .product .nat result)
            (Meaning.FirstOrder.MemoCache.cacheStep c ka.1 value)) →
        SFinite.Concentrated
          (Meaning.Space.Monad.Laws.embed .sfin
            (Meaning.Space.Types.space (Meaning.Memo.Chain.Carried state result))
            (Meaning.Safe.Meaning.meaning (m.targetCont y)
              (Meaning.Memo.Chain.MemoChain.targetCont_safe m nextSafe)
              ((value, kept),
                (ka,
                  ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x)))))
          after := by
    intro value kept same; subst same
    have equal := Meaning.Memo.Chain.MemoChain.targetCont_bind m nextSafe (SFinite.unit _) s c x ka
      (value,
        (Meaning.FirstOrder.List.encode (element := .product .nat result)
          (Meaning.FirstOrder.MemoCache.cacheStep c ka.1 value)))
    rw [SFinite.bind_unit] at equal
    change SFinite.Concentrated (Hom.apply (Meaning.Space.Monad.Laws.embed (Syntax.Type.Grade.join .sfin .prob) _) _) after
    rw [equal]
    intro _ first second agree
    refine SFinite.concentrated_bind_on _ _ ?_ first second agree
    intro _ first second agree
    refine continues ka value here first second fun next held => agree next ?_
    exact SFinite.concentrated_pure _ held
  show SFinite.Concentrated
    (Meaning.Space.Monad.Laws.embed .sfin
      (Meaning.Space.Types.space (Meaning.Memo.Chain.Carried state result))
      (Meaning.Safe.Meaning.meaning
        (Syntax.Core.Phrase.bind (left := .prob) (right := .sfin) m.targetRead (m.targetCont y))
        inner (ka, ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x))))
    after
  rw [show Meaning.Space.Monad.Laws.embed .sfin
        (Meaning.Space.Types.space (Meaning.Memo.Chain.Carried state result))
        (Meaning.Safe.Meaning.meaning
          (Syntax.Core.Phrase.bind (left := .prob) (right := .sfin) m.targetRead (m.targetCont y))
          inner
          (ka, ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x))) = _
      from Meaning.Safe.Meaning.bind_embed_everywhere (left := .prob) (right := .sfin) m.targetRead
        (m.targetCont y) inner (Meaning.Memo.Chain.MemoChain.targetRead_safe m bodySafe)
        (Meaning.Memo.Chain.MemoChain.targetCont_safe m nextSafe)
        (ka, ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x))]
  intro _ first second agree
  refine SFinite.concentrated_bind_on _ _ ?_ first second agree
  intro _ first second agree
  cases hit : Meaning.FirstOrder.MemoCache.cacheRead c ka.1 with
  | inl held =>
      rw [Meaning.Memo.Chain.MemoChain.targetRead_hit m bodySafe ka s c x hit]
      refine SFinite.concentrated_pure _ ?_ first second agree
      exact rest held (Meaning.FirstOrder.List.encode (element := .product .nat result) c)
        (congrArg (Meaning.FirstOrder.List.encode (element := .product .nat result))
          (Meaning.FirstOrder.MemoCache.cacheStep_hit held hit).symm)
  | inr empty =>
      cases empty; rw [Meaning.Memo.Chain.MemoChain.targetRead_miss m bodySafe ka s c x hit]
      refine SFinite.concentrated_bind _ _ (fun value => ?_) first second agree
      intro _ first second agree
      refine SFinite.concentrated_pure _ ?_ first second agree
      exact rest value _
        ((Meaning.Memo.Cache.appendHom_apply c ka.1 value).trans (congrArg
          (Meaning.FirstOrder.List.encode (element := .product .nat result))
          (Meaning.FirstOrder.MemoCache.cacheStep_miss value hit).symm))

/-- One target step at a state, cache and context, followed by a kernel of the
carried state: the choice's law, then on a hit the continuation at the cached
value with the cache unchanged, and on a miss a draw of the body at the key
followed by the continuation with the entry appended. -/
theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.targetStep_bind
    (bodySafe : Meaning.Safe m.body Measure.Set.univ) {y : input}
    (chooseSafe : Meaning.Safe (m.choose y) Measure.Set.univ)
    (nextSafe : Meaning.Safe (m.next y) Measure.Set.univ) {codomain : Space SFinite.realSource}
    (after : Hom (Meaning.Space.Types.space (Meaning.Memo.Chain.Carried state result))
      (SFinite.object codomain))
    (s : (Meaning.Space.Types.space state).Carrier) (c : Meaning.FirstOrder.MemoCache.Cache result)
    (x : (Meaning.Space.Types.environment context).Carrier) :
    ∃ kernel : Hom (Meaning.Space.Types.space (.product .nat aux)) (SFinite.object codomain),
      SFinite.bind
            (Meaning.Space.Monad.Laws.embed .sfin
              (Meaning.Space.Types.space (Meaning.Memo.Chain.Carried state result))
              (Meaning.Safe.Meaning.meaning (m.targetStep y)
                (Meaning.Memo.Chain.MemoChain.targetStep_safe m bodySafe chooseSafe nextSafe)
                ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x)))
            after =
          SFinite.bind (Meaning.Safe.Meaning.meaning (m.choose y) chooseSafe (s, x)) kernel ∧
        ∀ ka : (Meaning.Space.Types.space (.product .nat aux)).Carrier,
          (∀ held,
              Meaning.FirstOrder.MemoCache.cacheRead c ka.1 = .inl held →
                kernel ka =
                  SFinite.bind
                    (Meaning.Safe.Meaning.meaning (m.next y) nextSafe (held, (ka, (s, x))))
                    (Hom.comp after
                      (Space.pair (Hom.identity _)
                        (Hom.constant _ _
                          (Meaning.FirstOrder.List.encode (element := .product .nat result) c))))) ∧
            (Meaning.FirstOrder.MemoCache.cacheRead c ka.1 = .inr () →
              ∃ drawn : Hom (Meaning.Space.Types.space result) (SFinite.object codomain),
                kernel ka =
                    SFinite.bind
                      (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space result)
                        (Meaning.Safe.Meaning.meaning m.body bodySafe (ka.1, x)))
                      drawn ∧
                  ∀ v,
                    drawn v =
                      SFinite.bind
                        (Meaning.Safe.Meaning.meaning (m.next y) nextSafe (v, (ka, (s, x))))
                        (Hom.comp after
                          (Space.pair (Hom.identity _)
                            (Hom.constant _ _
                              (Meaning.FirstOrder.List.encode (element := .product .nat result)
                                (c ++
                                  ([(ka.1, v)] : Meaning.FirstOrder.MemoCache.Cache
                                    result))))))) := by
  have readSafe := Meaning.Memo.Chain.MemoChain.targetRead_safe m bodySafe
  have contSafe := Meaning.Memo.Chain.MemoChain.targetCont_safe m nextSafe
  have inner := Meaning.Safe.bind readSafe contSafe
  have substituted := Meaning.Safe.subst (m.choose y)
    (chooseSubst (context := context) (state := state) (result := result))
    Meaning.Memo.Chain.MemoChain.chooseImages chooseSafe
  refine ⟨Hom.comp (SFinite.extend after)
      (Hom.comp
        (Meaning.Space.Monad.Laws.embed .sfin
          (Meaning.Space.Types.space (Meaning.Memo.Chain.Carried state result)))
        (Hom.comp
          (Meaning.Safe.Meaning.meaning
            (Syntax.Core.Phrase.bind (left := .prob) (right := .sfin) m.targetRead (m.targetCont y))
            inner)
          (Space.pair (Hom.identity _)
            (Hom.constant _ _
              ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x))))),
    ?_, fun ka => ⟨fun held hit => ?_, fun miss => ?_⟩⟩
  · refine (congrArg (SFinite.bind · _)
        (Meaning.Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .sfin)
          ((m.choose y).subst chooseSubst)
          (Syntax.Core.Phrase.bind (left := .prob) (right := .sfin) m.targetRead (m.targetCont y))
          (Meaning.Memo.Chain.MemoChain.targetStep_safe m bodySafe chooseSafe nextSafe) substituted
          inner
          ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x))).trans
      ((SFinite.bind_assoc _ _ _).trans ?_)
    exact congrArg (SFinite.bind · _)
      (Meaning.Safe.Meaning.subst_at (m.choose y) chooseSafe chooseSubst
        Meaning.Memo.Chain.MemoChain.chooseImages substituted _ (s, x)
        (Meaning.Memo.Chain.MemoChain.chooseAgreement s c x))
  · show SFinite.bind
        (Meaning.Space.Monad.Laws.embed (Syntax.Type.Grade.join .prob .sfin)
          (Meaning.Space.Types.space (Meaning.Memo.Chain.Carried state result))
          (Meaning.Safe.Meaning.meaning
            (Syntax.Core.Phrase.bind (left := .prob) (right := .sfin) m.targetRead (m.targetCont y))
            inner
            (ka, ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x))))
        _ = _
    refine (congrArg (SFinite.bind · _)
        (Meaning.Safe.Meaning.bind_embed_everywhere (left := .prob) (right := .sfin) m.targetRead
          (m.targetCont y) inner readSafe contSafe
          (ka,
            ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x)))).trans
      ((SFinite.bind_assoc _ _ _).trans ?_)
    refine (congrArg (SFinite.bind · _)
        (Meaning.Memo.Chain.MemoChain.targetRead_hit m bodySafe ka s c x hit)).trans
      ((SFinite.pure_bind _ _).trans ?_)
    exact Meaning.Memo.Chain.MemoChain.targetCont_bind m nextSafe after s c x ka
      (held, (Meaning.FirstOrder.List.encode (element := .product .nat result) c))
  · refine ⟨Hom.comp
        (SFinite.extend (Hom.comp (SFinite.extend after)
          (Hom.comp
            (Meaning.Space.Monad.Laws.embed .sfin
              (Meaning.Space.Types.space (Meaning.Memo.Chain.Carried state result)))
            (Hom.comp (Meaning.Safe.Meaning.meaning (m.targetCont y) contSafe)
              (Space.pair (Hom.identity _)
                (Hom.constant _ _
                  (ka,
                    ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)),
                      x))))))))
        (Hom.comp (SFinite.unit _)
          (Space.pair (Hom.identity _) (Meaning.Memo.Cache.appendHom c ka.1))),
      ?_, fun v => ?_⟩
    · show SFinite.bind
          (Meaning.Space.Monad.Laws.embed (Syntax.Type.Grade.join .prob .sfin)
            (Meaning.Space.Types.space (Meaning.Memo.Chain.Carried state result))
            (Meaning.Safe.Meaning.meaning
              (Syntax.Core.Phrase.bind (left := .prob) (right := .sfin) m.targetRead
                (m.targetCont y))
              inner
              (ka, ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x))))
          _ = _
      refine (congrArg (SFinite.bind · _)
          (Meaning.Safe.Meaning.bind_embed_everywhere (left := .prob) (right := .sfin) m.targetRead
            (m.targetCont y) inner readSafe contSafe
            (ka,
              ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)),
                x)))).trans
        ((SFinite.bind_assoc _ _ _).trans ?_)
      exact (congrArg (SFinite.bind · _)
          (Meaning.Memo.Chain.MemoChain.targetRead_miss m bodySafe ka s c x miss)).trans
        (SFinite.bind_assoc _ _ _)
    · refine (Meaning.Space.Laws.extend_unit_apply _ _ v).trans
        ((Meaning.Memo.Chain.MemoChain.targetCont_bind m nextSafe after s c x ka _).trans ?_)
      exact congrArg
        (fun cache : (Meaning.Space.Types.space (Meaning.FirstOrder.MemoCache.cacheTy result)).Carrier =>
          SFinite.bind (Meaning.Safe.Meaning.meaning (m.next y) nextSafe (v, (ka, (s, x))))
            (Hom.comp after (Space.pair (Hom.identity _) (Hom.constant _ _ cache))))
        (Meaning.Memo.Cache.appendHom_apply c ka.1 v)

/-- One target step followed by the rest of the run: the choice's law, then on
a hit the continuation at the cached value with the cache unchanged, and on a
miss a draw of the body at the key followed by the continuation with the entry
appended. -/
theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.targetRun_cons {y : input} {ys : List input}
    (ready : Meaning.Memo.Chain.MemoChain.Ready m (y :: ys)) {grade : Syntax.Type.Grade}
    (tail : Syntax.Core.Code (Meaning.Memo.Chain.Carried state result :: context) grade observed)
    (tailSafe : Meaning.Safe tail Measure.Set.univ) (s : (Meaning.Space.Types.space state).Carrier)
    (c : Meaning.FirstOrder.MemoCache.Cache result)
    (x : (Meaning.Space.Types.environment context).Carrier) :
    ∃ kernel : Hom (Meaning.Space.Types.space (.product .nat aux))
        (SFinite.object (Meaning.Space.Types.space observed)),
      Meaning.Memo.Chain.MemoChain.targetRun ready tail tailSafe
            ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x) =
          SFinite.bind
            (Meaning.Safe.Meaning.meaning (m.choose y) (ready.choose y (List.Mem.head _)) (s, x))
            kernel ∧
        ∀ ka : (Meaning.Space.Types.space (.product .nat aux)).Carrier,
          (∀ held,
              Meaning.FirstOrder.MemoCache.cacheRead c ka.1 = .inl held →
                kernel ka =
                  SFinite.bind
                    (Meaning.Safe.Meaning.meaning (m.next y) (ready.next y (List.Mem.head _))
                      (held, (ka, (s, x))))
                    (Hom.comp (Meaning.Memo.Chain.MemoChain.targetRun ready.tail tail tailSafe)
                      (Space.pair
                        (Space.pair (Hom.identity _)
                          (Hom.constant _ _
                            (Meaning.FirstOrder.List.encode (element := .product .nat result) c)))
                        (Hom.constant _ _ x)))) ∧
            (Meaning.FirstOrder.MemoCache.cacheRead c ka.1 = .inr () →
              ∃ drawn : Hom (Meaning.Space.Types.space result) (SFinite.object (Meaning.Space.Types.space observed)),
                kernel ka =
                    SFinite.bind
                      (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space result)
                        (Meaning.Safe.Meaning.meaning m.body ready.body (ka.1, x)))
                      drawn ∧
                  ∀ v,
                    drawn v =
                      SFinite.bind
                        (Meaning.Safe.Meaning.meaning (m.next y) (ready.next y (List.Mem.head _))
                          (v, (ka, (s, x))))
                        (Hom.comp (Meaning.Memo.Chain.MemoChain.targetRun ready.tail tail tailSafe)
                          (Space.pair
                            (Space.pair (Hom.identity _)
                              (Hom.constant _ _
                                (Meaning.FirstOrder.List.encode (element := .product .nat result)
                                  (c ++
                                    ([(ka.1, v)] : Meaning.FirstOrder.MemoCache.Cache result)))))
                            (Hom.constant _ _ x)))) := by
  obtain ⟨kernel, run, spec⟩ := Meaning.Memo.Chain.MemoChain.targetStep_bind ready.body (ready.choose y (List.Mem.head _))
    (ready.next y (List.Mem.head _))
    (Space.curry (Hom.comp (Meaning.Memo.Chain.MemoChain.targetRun ready.tail tail tailSafe) Meaning.FirstOrder.MemoCache.shiftHead) ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x)) s c x
  exact ⟨kernel,
    (Meaning.Memo.Cache.chainRun_cons m.targetStep tail tailSafe y ys _
        ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x)).trans
      run,
    spec⟩

theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.targetTail_apply {ys : List input}
    (ready : Meaning.Memo.Chain.MemoChain.Ready m ys)
    (s : (Meaning.Space.Types.space state).Carrier) (c : Meaning.FirstOrder.MemoCache.Cache result)
    (x : (Meaning.Space.Types.environment context).Carrier) :
    Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space observed)
        (Meaning.Safe.Meaning.meaning m.targetTail
          (Meaning.Memo.Chain.MemoChain.targetTail_safe ready)
          ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x)) =
      SFinite.bind
        (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space (.arrow .nat result))
          (Meaning.Space.Countable.memValue .nat ready.firstOrder
            (Meaning.Safe.Meaning.meaning m.body ready.body) x))
        (Hom.comp (SFinite.unit _)
          (Hom.comp (Meaning.Safe.Meaning.meaning m.observe ready.observe)
            (Meaning.Memo.Chain.MemoChain.sourceAt s c x))) := by
  have weakened := Meaning.Safe.rename _
    (Syntax.Binding.Renaming.weaken (Meaning.Memo.Chain.Carried state result))
    (Meaning.Memo.Chain.MemoChain.table_safe ready)
  have substituted := Meaning.Safe.subst m.observe
    (tailSubst (context := context) (state := state) (result := result))
    Meaning.Memo.Chain.MemoChain.tailImages ready.observe
  refine (Meaning.Safe.Meaning.bind_embed_everywhere (left := .prob) (right := .prob) _ _
      (Meaning.Memo.Chain.MemoChain.targetTail_safe ready) weakened (Meaning.Safe.ret substituted)
      _).trans
    (SFinite.bind_congr
      (congrArg
        (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space (.arrow .nat result)))
        ((Meaning.Safe.Meaning.rename_at (Syntax.Core.Code.mem .nat m.body)
            (Meaning.Memo.Chain.MemoChain.table_safe ready) (Syntax.Binding.Renaming.weaken _)
            weakened _ x fun _ => rfl).trans
          (congrArg (fun value => Hom.toFun value x)
            (Meaning.Safe.Values.mem_firstOrder .nat m.body ready.body ready.firstOrder))))
      fun t =>
        (congrArg (Meaning.Space.Monad.Laws.embed .prob _)
            (Meaning.Fold.Laws.ret_everywhere _ _ _)).trans
          ((Meaning.Space.Laws.embed_unit .prob _).trans (congrArg (SFinite.pure _)
            (Meaning.Safe.Meaning.subst_at m.observe ready.observe tailSubst
              Meaning.Memo.Chain.MemoChain.tailImages substituted _ _
              (Meaning.Memo.Chain.MemoChain.tailAgreement s c x t)))))

theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.targetStart_bind {ys : List input}
    (ready : Meaning.Memo.Chain.MemoChain.Ready m ys)
    (x : (Meaning.Space.Types.environment context).Carrier)
    (kernel : Hom (Meaning.Space.Types.space (Meaning.Memo.Chain.Carried state result))
      (SFinite.object (Meaning.Space.Types.space observed))) :
    SFinite.bind
        (Meaning.Safe.Meaning.meaning m.targetStart
          (Meaning.Memo.Chain.MemoChain.targetStart_safe ready) x)
        kernel =
      SFinite.bind (Meaning.Safe.Meaning.meaning m.start ready.start x)
        (Hom.comp kernel
          (Space.pair (Hom.identity _)
            (Hom.constant _ _
              (Meaning.FirstOrder.List.encode (element := .product .nat result) [])))) := by
  have pairSafe : Meaning.Safe
      (Syntax.Core.Phrase.ret (.pair (.var .head) .listNil) : Syntax.Core.Code (state :: context)
        .prob (Meaning.Memo.Chain.Carried state result))
      Measure.Set.univ :=
    Meaning.Safe.ret (Meaning.Safe.pair (Meaning.Safe.var _) Meaning.Safe.listNil)
  rw [show Meaning.Safe.Meaning.meaning m.targetStart
        (Meaning.Memo.Chain.MemoChain.targetStart_safe ready) x = _
      from Meaning.Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .prob) _ _
        (Meaning.Memo.Chain.MemoChain.targetStart_safe ready) ready.start pairSafe x,
    SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun point => ?_
  rw [Meaning.Fold.Laws.extend_ret_apply]
  simp (disch := safe) only [meaning_simps]
  rfl

/-! ### The law -/

variable (m)

variable {m}

/-- The source after a read, as a kernel of the new state and the table. -/
noncomputable def _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.afterKernel
    {codomain : Space SFinite.realSource}
    (tail : Hom (Meaning.Space.Types.environment (state :: .arrow .nat result :: context))
      (SFinite.object codomain))
    (cache : Meaning.FirstOrder.MemoCache.Cache result)
    (x : (Meaning.Space.Types.environment context).Carrier) :
    Hom
      (Space.product (Meaning.Space.Types.space state)
        (Meaning.Space.Types.space (.arrow .nat result)))
      (SFinite.object codomain) :=
  Hom.comp tail
    (Space.pair (Space.first _ _)
      (Space.pair
        (Meaning.Memo.Cache.overlayHom
          (Hom.constant _ _
            (Meaning.FirstOrder.List.encode (element := .product .nat result) cache))
          (Space.second _ _))
        (Hom.constant _ _ x)))

/-- A source step after the choice, as a kernel of the choice and the table. -/
noncomputable def _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.readKernel
    {codomain : Space SFinite.realSource}
    (next : Hom (Meaning.Space.Types.environment (result :: .product .nat aux :: state :: context))
      (SFinite.object (Meaning.Space.Types.space state)))
    (tail : Hom (Meaning.Space.Types.environment (state :: .arrow .nat result :: context))
      (SFinite.object codomain))
    (s : (Meaning.Space.Types.space state).Carrier) (c : Meaning.FirstOrder.MemoCache.Cache result)
    (x : (Meaning.Space.Types.environment context).Carrier) :
    Hom
      (Space.product (Meaning.Space.Types.space (.product .nat aux))
        (Meaning.Space.Types.space (.arrow .nat result)))
      (SFinite.object codomain) :=
  SFinite.bindContext
    (Hom.comp next
      (Space.pair
        (Hom.comp
          (Space.evaluate (Meaning.Space.Types.space .nat) (Meaning.Space.Types.space result))
          (Space.pair
            (Meaning.Memo.Cache.overlayHom
              (Hom.constant _ _
                (Meaning.FirstOrder.List.encode (element := .product .nat result) c))
              (Space.second _ _))
            (Hom.comp (Space.first (Meaning.Space.Types.space .nat) (Meaning.Space.Types.space aux))
              (Space.first _ _))))
        (Space.pair (Space.first _ _) (Hom.constant _ _ (s, x)))))
    (Hom.comp tail
      (Space.pair (Space.second _ _)
        (Space.pair
          (Meaning.Memo.Cache.overlayHom
            (Hom.constant _ _ (Meaning.FirstOrder.List.encode (element := .product .nat result) c))
            (Hom.comp (Space.second _ _) (Space.first _ _)))
          (Hom.constant _ _ x))))

/-- A source step after a fresh value at the chosen key, as a kernel of the
value and the table. -/
noncomputable def _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.freshKernel
    {codomain : Space SFinite.realSource}
    (next : Hom (Meaning.Space.Types.environment (result :: .product .nat aux :: state :: context))
      (SFinite.object (Meaning.Space.Types.space state)))
    (tail : Hom (Meaning.Space.Types.environment (state :: .arrow .nat result :: context))
      (SFinite.object codomain))
    (c : Meaning.FirstOrder.MemoCache.Cache result)
    (ka : (Meaning.Space.Types.space (.product .nat aux)).Carrier)
    (s : (Meaning.Space.Types.space state).Carrier)
    (x : (Meaning.Space.Types.environment context).Carrier) :
    Hom
      (Space.product (Meaning.Space.Types.space result)
        (Meaning.Space.Types.space (.arrow .nat result)))
      (SFinite.object codomain) :=
  SFinite.bindContext (Hom.comp next (Space.pair (Space.first _ _) (Hom.constant _ _ (ka, (s, x)))))
    (Hom.comp tail
      (Space.pair (Space.second _ _)
        (Space.pair
          (Meaning.Memo.Cache.overlayHom
            (Hom.comp (Meaning.Memo.Cache.appendHom c ka.1)
              (Hom.comp (Space.first _ _) (Space.first _ _)))
            (Hom.comp (Space.second _ _) (Space.first _ _)))
          (Hom.constant _ _ x))))

theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.readKernel_apply
    {codomain : Space SFinite.realSource}
    (next : Hom (Meaning.Space.Types.environment (result :: .product .nat aux :: state :: context))
      (SFinite.object (Meaning.Space.Types.space state)))
    (tail : Hom (Meaning.Space.Types.environment (state :: .arrow .nat result :: context))
      (SFinite.object codomain))
    (s : (Meaning.Space.Types.space state).Carrier) (c : Meaning.FirstOrder.MemoCache.Cache result)
    (x : (Meaning.Space.Types.environment context).Carrier)
    (ka : (Meaning.Space.Types.space (.product .nat aux)).Carrier)
    (t : (Meaning.Space.Types.space (.arrow .nat result)).Carrier) :
    Meaning.Memo.Chain.MemoChain.readKernel next tail s c x (ka, t) =
      SFinite.bind (next (Meaning.Memo.Cache.overlay c t ka.1, (ka, (s, x))))
        (Hom.comp (Meaning.Memo.Chain.MemoChain.afterKernel tail c x)
          (Space.pair (Hom.identity _) (Hom.constant _ _ t))) :=
  (SFinite.bindContext_apply _ _ _).trans (SFinite.bind_congr rfl fun _ => rfl)

theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.freshKernel_apply
    {codomain : Space SFinite.realSource}
    (next : Hom (Meaning.Space.Types.environment (result :: .product .nat aux :: state :: context))
      (SFinite.object (Meaning.Space.Types.space state)))
    (tail : Hom (Meaning.Space.Types.environment (state :: .arrow .nat result :: context))
      (SFinite.object codomain))
    (c : Meaning.FirstOrder.MemoCache.Cache result)
    (ka : (Meaning.Space.Types.space (.product .nat aux)).Carrier)
    (s : (Meaning.Space.Types.space state).Carrier)
    (x : (Meaning.Space.Types.environment context).Carrier)
    (v : (Meaning.Space.Types.space result).Carrier)
    (t : (Meaning.Space.Types.space (.arrow .nat result)).Carrier) :
    Meaning.Memo.Chain.MemoChain.freshKernel next tail c ka s x (v, t) =
      SFinite.bind (next (v, (ka, (s, x))))
        (Hom.comp
          (Meaning.Memo.Chain.MemoChain.afterKernel tail
            (c ++ ([(ka.1, v)] : Meaning.FirstOrder.MemoCache.Cache result)) x)
          (Space.pair (Hom.identity _) (Hom.constant _ _ t))) :=
  (SFinite.bindContext_apply _ _ _).trans (SFinite.bind_congr rfl fun point =>
    congrArg
      (fun cache : (Meaning.Space.Types.space (Meaning.FirstOrder.MemoCache.cacheTy result)).Carrier =>
        tail (point,
          (Meaning.Safe.Meaning.meaning (Meaning.FirstOrder.MemoCache.overlayCode result)
              (Meaning.Memo.Cache.overlayCode_safe result) (t, (cache, ())),
            x)))
      (Meaning.Memo.Cache.appendHom_apply c ka.1 v))

variable (m)

/-- The source's state, table and context for a target's state, cache and
context: the table drawn from the memoizer and read through the cache. -/
noncomputable def _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.relate
    (bodySafe : Meaning.Safe m.body Measure.Set.univ) (firstOrder : Syntax.FirstOrder result) :
    Hom (Meaning.Space.Types.environment (Meaning.Memo.Chain.Carried state result :: context))
      (SFinite.object (Meaning.Space.Types.environment (state :: .arrow .nat result :: context))) :=
  SFinite.bindContext
    (Hom.comp
      (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space (.arrow .nat result)))
      (Hom.comp
        (Meaning.Space.Countable.memValue .nat firstOrder
          (Meaning.Safe.Meaning.meaning m.body bodySafe))
        (Space.second _ _)))
    (Hom.comp (SFinite.unit _)
      (Space.pair (Hom.comp (Space.first _ _) (Hom.comp (Space.first _ _) (Space.first _ _)))
        (Space.pair
          (Meaning.Memo.Cache.overlayHom
            (Hom.comp (Space.second _ _) (Hom.comp (Space.first _ _) (Space.first _ _)))
            (Space.second _ _))
          (Hom.comp (Space.second _ _) (Space.first _ _)))))

theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.relate_apply
    (bodySafe : Meaning.Safe m.body Measure.Set.univ) (firstOrder : Syntax.FirstOrder result)
    (s : (Meaning.Space.Types.space state).Carrier) (c : Meaning.FirstOrder.MemoCache.Cache result)
    (x : (Meaning.Space.Types.environment context).Carrier) {codomain : Space SFinite.realSource}
    (kernel : Hom (Meaning.Space.Types.environment (state :: .arrow .nat result :: context))
      (SFinite.object codomain)) :
    SFinite.bind
        (Meaning.Memo.Chain.MemoChain.relate m bodySafe firstOrder
          ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x))
        kernel =
      SFinite.bind
        (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space (.arrow .nat result))
          (Meaning.Space.Countable.memValue .nat firstOrder
            (Meaning.Safe.Meaning.meaning m.body bodySafe) x))
        (Hom.comp kernel (Meaning.Memo.Chain.MemoChain.sourceAt s c x)) := by
  rw [Meaning.Memo.Chain.MemoChain.relate, SFinite.bindContext_apply, SFinite.bind_assoc]
  exact SFinite.bind_congr rfl fun _ => SFinite.pure_bind _ _

theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.relate_eq
    (bodySafe : Meaning.Safe m.body Measure.Set.univ) (firstOrder : Syntax.FirstOrder result)
    (s : (Meaning.Space.Types.space state).Carrier) (c : Meaning.FirstOrder.MemoCache.Cache result)
    (x : (Meaning.Space.Types.environment context).Carrier) :
    Meaning.Memo.Chain.MemoChain.relate m bodySafe firstOrder
        ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x) =
      SFinite.bind
        (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space (.arrow .nat result))
          (Meaning.Space.Countable.memValue .nat firstOrder
            (Meaning.Safe.Meaning.meaning m.body bodySafe) x))
        (Hom.comp (SFinite.unit _) (Meaning.Memo.Chain.MemoChain.sourceAt s c x)) :=
  (SFinite.bind_unit _).symm.trans
    (Meaning.Memo.Chain.MemoChain.relate_apply m bodySafe firstOrder s c x _)

variable {m}

/-- One cached step commutes with drawing the table: a target step followed by
the table read through the new cache is the table read through the old cache
followed by the source step. A miss is exact because the source reads the
table at the missed key only there (`lazyRead`). -/
theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.targetStep_fusion
    (bodySafe : Meaning.Safe m.body Measure.Set.univ) (firstOrder : Syntax.FirstOrder result)
    {y : input} (chooseSafe : Meaning.Safe (m.choose y) Measure.Set.univ)
    (nextSafe : Meaning.Safe (m.next y) Measure.Set.univ)
    (point : (Meaning.Space.Types.environment
      (Meaning.Memo.Chain.Carried state result :: context)).Carrier) :
    SFinite.bind
        (Meaning.Memo.Cache.chainStep (m.targetStep y)
          (Meaning.Memo.Chain.MemoChain.targetStep_safe m bodySafe chooseSafe nextSafe) point)
        (Meaning.Memo.Chain.MemoChain.relate m bodySafe firstOrder) =
      SFinite.bind (Meaning.Memo.Chain.MemoChain.relate m bodySafe firstOrder point)
        (Meaning.Memo.Cache.chainStep (m.sourceStep y)
          (Meaning.Memo.Chain.MemoChain.sourceStep_safe m chooseSafe nextSafe)) := by
  obtain ⟨⟨s, c⟩, x⟩ := point
  obtain ⟨c, rfl⟩ : ∃ cache : Meaning.FirstOrder.MemoCache.Cache result, Meaning.FirstOrder.List.encode (element := .product .nat result) cache = c :=
    ⟨Meaning.FirstOrder.List.decode (element := .product .nat result) c, Meaning.FirstOrder.List.encode_decode c⟩
  rw [Meaning.Memo.Cache.chainStep_apply, Meaning.Memo.Chain.MemoChain.relate_apply]
  obtain ⟨kernel, run, spec⟩ := Meaning.Memo.Chain.MemoChain.targetStep_bind bodySafe chooseSafe nextSafe
    (Space.curry (Hom.comp (Meaning.Memo.Chain.MemoChain.relate m bodySafe firstOrder) Meaning.FirstOrder.MemoCache.shiftHead) ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x)) s c x
  have continue_ : ∀ (cache : Meaning.FirstOrder.MemoCache.Cache result)
      (next : SFinite.Law (Meaning.Space.Types.space state)),
      SFinite.bind next
          (Hom.comp
            (Space.curry
              (Hom.comp (Meaning.Memo.Chain.MemoChain.relate m bodySafe firstOrder)
                Meaning.FirstOrder.MemoCache.shiftHead)
              ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x))
            (Space.pair (Hom.identity _)
              (Hom.constant _ _
                (Meaning.FirstOrder.List.encode (element := .product .nat result) cache)))) =
        SFinite.bind
          (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space (.arrow .nat result))
            (Meaning.Space.Countable.memValue .nat firstOrder
              (Meaning.Safe.Meaning.meaning m.body bodySafe) x))
          (SFinite.bindContext (Hom.constant _ _ next)
            (Hom.comp (Meaning.Memo.Chain.MemoChain.afterKernel (SFinite.unit _) cache x)
              (Space.swap _ _))) := by
    intro cache next
    rw [← SFinite.bind_comm]
    refine SFinite.bind_congr rfl fun point => ?_
    show Meaning.Memo.Chain.MemoChain.relate m bodySafe firstOrder
        ((point, (Meaning.FirstOrder.List.encode (element := .product .nat result) cache)), x) = _
    rw [Meaning.Memo.Chain.MemoChain.relate_eq, SFinite.bindContext_apply]
    exact SFinite.bind_congr rfl fun _ => rfl
  rw [run]
  refine Meaning.Space.Laws.bind_exchange _ _
    (Meaning.Memo.Chain.MemoChain.readKernel
      (Hom.comp (Meaning.Space.Monad.Laws.embed .sfin (Meaning.Space.Types.space state))
        (Meaning.Safe.Meaning.meaning (m.next y) nextSafe))
      (SFinite.unit _) s c x)
    kernel _ (fun ka => ?_) (fun t => ?_)
  · obtain ⟨hitCase, missCase⟩ := spec ka
    cases read : Meaning.FirstOrder.MemoCache.cacheRead c ka.1 with
    | inl held =>
        rw [hitCase held read, continue_ c]
        refine SFinite.bind_congr rfl fun t => ?_
        rw [SFinite.bindContext_apply]
        show _ = Meaning.Memo.Chain.MemoChain.readKernel
            (Hom.comp (Meaning.Space.Monad.Laws.embed .sfin (Meaning.Space.Types.space state))
              (Meaning.Safe.Meaning.meaning (m.next y) nextSafe))
            (SFinite.unit _) s c x (ka, t)
        rw [Meaning.Memo.Chain.MemoChain.readKernel_apply]
        exact SFinite.bind_congr
          (congrArg (fun v => Meaning.Safe.Meaning.meaning (m.next y) nextSafe (v, (ka, (s, x))))
            (Meaning.Memo.Cache.overlay_hit t read).symm)
          fun _ => rfl
    | inr empty =>
        cases empty
        obtain ⟨drawn, drawnEq, drawnSpec⟩ := missCase read
        have step : ∀ v,
            drawn v =
              SFinite.bindContext
                (Hom.constant _ _
                  (Meaning.Space.Monad.Laws.embed .prob
                    (Meaning.Space.Types.space (.arrow .nat result))
                    (Meaning.Space.Countable.memValue .nat firstOrder
                      (Meaning.Safe.Meaning.meaning m.body bodySafe) x)))
                (Meaning.Memo.Chain.MemoChain.freshKernel
                  (Hom.comp (Meaning.Space.Monad.Laws.embed .sfin (Meaning.Space.Types.space state))
                    (Meaning.Safe.Meaning.meaning (m.next y) nextSafe))
                  (SFinite.unit _) c ka s x)
                v := by
          intro v
          rw [drawnSpec v, continue_, SFinite.bindContext_apply]
          refine SFinite.bind_congr rfl fun t => ?_
          rw [SFinite.bindContext_apply]
          show _ = Meaning.Memo.Chain.MemoChain.freshKernel
              (Hom.comp (Meaning.Space.Monad.Laws.embed .sfin (Meaning.Space.Types.space state))
                (Meaning.Safe.Meaning.meaning (m.next y) nextSafe))
              (SFinite.unit _) c ka s x (v, t)
          rw [Meaning.Memo.Chain.MemoChain.freshKernel_apply]
          exact SFinite.bind_congr rfl fun _ => rfl
        rw [drawnEq]
        refine (SFinite.bind_congr rfl step).trans
          ((Meaning.FirstOrder.MemoCache.lazyRead firstOrder
              (Meaning.Safe.Meaning.meaning m.body bodySafe) x ka.1 _ fun v t other agree =>
                ?_).symm.trans
            (SFinite.bind_congr rfl fun t => ?_))
        · rw [Meaning.Memo.Chain.MemoChain.freshKernel_apply,
            Meaning.Memo.Chain.MemoChain.freshKernel_apply]
          exact SFinite.bind_congr rfl fun point =>
            congrArg
              (fun table =>
                SFinite.unit
                  (Meaning.Space.Types.environment (state :: .arrow .nat result :: context))
                  (point, (table, x)))
              (Meaning.Memo.Cache.overlay_append_agree c ka.1 v agree)
        · show Meaning.Memo.Chain.MemoChain.freshKernel
              (Hom.comp (Meaning.Space.Monad.Laws.embed .sfin (Meaning.Space.Types.space state))
                (Meaning.Safe.Meaning.meaning (m.next y) nextSafe))
              (SFinite.unit _) c ka s x (t ka.1, t) =
            Meaning.Memo.Chain.MemoChain.readKernel
              (Hom.comp (Meaning.Space.Monad.Laws.embed .sfin (Meaning.Space.Types.space state))
                (Meaning.Safe.Meaning.meaning (m.next y) nextSafe))
              (SFinite.unit _) s c x (ka, t)
          rw [Meaning.Memo.Chain.MemoChain.freshKernel_apply,
            Meaning.Memo.Chain.MemoChain.readKernel_apply]
          exact SFinite.bind_congr
            (congrArg (fun v => Meaning.Safe.Meaning.meaning (m.next y) nextSafe (v, (ka, (s, x))))
              (Meaning.Memo.Cache.overlay_miss t read).symm)
            fun point =>
              congrArg
                (fun table =>
                  SFinite.unit
                    (Meaning.Space.Types.environment (state :: .arrow .nat result :: context))
                    (point, (table, x)))
                (Meaning.Memo.Cache.overlay_append_self c t ka.1)
  · refine (SFinite.bind_unit _).symm.trans ((Meaning.Memo.Cache.chainStep_apply _ _ _ _).trans ?_)
    refine Meaning.Memo.Chain.MemoChain.sourceStep_bind chooseSafe nextSafe s
      (Meaning.Memo.Cache.overlay c t) x _ _ fun ka => ?_
    show Meaning.Memo.Chain.MemoChain.readKernel
        (Hom.comp (Meaning.Space.Monad.Laws.embed .sfin (Meaning.Space.Types.space state))
          (Meaning.Safe.Meaning.meaning (m.next y) nextSafe))
        (SFinite.unit _) s c x (ka, t) = _
    rw [Meaning.Memo.Chain.MemoChain.readKernel_apply]
    exact SFinite.bind_congr rfl fun _ => rfl

/-- The target's steps from a state and cache, then the table drawn after them,
are the table drawn and read through the cache, then the source's steps: the
fusion of the chain's kernels along `targetStep_fusion`. -/
theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.targetRun_law (ys : List input)
    (ready : Meaning.Memo.Chain.MemoChain.Ready m ys)
    (s : (Meaning.Space.Types.space state).Carrier) (c : Meaning.FirstOrder.MemoCache.Cache result)
    (x : (Meaning.Space.Types.environment context).Carrier) :
    Meaning.Memo.Chain.MemoChain.targetRun ready m.targetTail
        (Meaning.Memo.Chain.MemoChain.targetTail_safe ready)
        ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x) =
      SFinite.bind
        (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space (.arrow .nat result))
          (Meaning.Space.Countable.memValue .nat ready.firstOrder
            (Meaning.Safe.Meaning.meaning m.body ready.body) x))
        (Hom.comp (Meaning.Memo.Chain.MemoChain.sourceRun ready)
          (Meaning.Memo.Chain.MemoChain.sourceAt s c x)) := by
  have observeAt : ∀ point,
      Hom.comp (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space observed))
          (Meaning.Safe.Meaning.meaning m.targetTail
            (Meaning.Memo.Chain.MemoChain.targetTail_safe ready))
          point =
        SFinite.bind (Meaning.Memo.Chain.MemoChain.relate m ready.body ready.firstOrder point)
          (Hom.comp (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space observed))
            (Meaning.Safe.Meaning.meaning (Syntax.Core.Phrase.ret m.observe)
              (Meaning.Safe.ret ready.observe))) := by
    rintro ⟨⟨s', c'⟩, x'⟩
    obtain ⟨c', rfl⟩ : ∃ cache : Meaning.FirstOrder.MemoCache.Cache result, Meaning.FirstOrder.List.encode (element := .product .nat result) cache = c' :=
      ⟨Meaning.FirstOrder.List.decode (element := .product .nat result) c', Meaning.FirstOrder.List.encode_decode c'⟩
    refine (Meaning.Memo.Chain.MemoChain.targetTail_apply ready s' c' x').trans ?_
    rw [Meaning.Memo.Chain.MemoChain.relate_apply]
    exact SFinite.bind_congr rfl fun _ =>
      (Meaning.Space.Laws.embed_unit .prob _).symm.trans (congrArg
        (Meaning.Space.Monad.Laws.embed .prob _) (Meaning.Fold.Laws.ret_everywhere _ _ _).symm)
  have fused := Meaning.FirstOrder.Fold.kernel_fusion
    (Meaning.Memo.Chain.MemoChain.relate m ready.body ready.firstOrder)
    (fun y : {y : input // y ∈ ys} =>
      Meaning.Memo.Cache.chainStep (m.sourceStep y.1)
        (Meaning.Memo.Chain.MemoChain.sourceStep_safe m (ready.choose y.1 y.2)
          (ready.next y.1 y.2)))
    (fun y : {y : input // y ∈ ys} =>
      Meaning.Memo.Cache.chainStep (m.targetStep y.1)
        (Meaning.Memo.Chain.MemoChain.targetStep_safe m ready.body (ready.choose y.1 y.2)
          (ready.next y.1 y.2)))
    ys.attach
    (fun y _ point =>
      Meaning.Memo.Chain.MemoChain.targetStep_fusion ready.body ready.firstOrder
        (ready.choose y.1 y.2) (ready.next y.1 y.2) point)
    ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x)
  refine (Meaning.Memo.Cache.chainRun_kernel m.targetStep m.targetTail
      (Meaning.Memo.Chain.MemoChain.targetTail_safe ready) ys _
      ((s, (Meaning.FirstOrder.List.encode (element := .product .nat result) c)), x)).trans
    ?_
  rw [Meaning.Memo.Cache.chainKernel_attach]
  refine (SFinite.bind_congr
      (right := Hom.comp
        (SFinite.extend (Hom.comp
          (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space observed))
          (Meaning.Safe.Meaning.meaning (Syntax.Core.Phrase.ret m.observe)
            (Meaning.Safe.ret ready.observe))))
        (Meaning.Memo.Chain.MemoChain.relate m ready.body ready.firstOrder))
      rfl observeAt).trans
    ?_
  refine (SFinite.bind_assoc _ _ _).symm.trans ?_
  refine (congrArg (SFinite.bind · _) fused).trans ?_
  refine (SFinite.bind_assoc _ _ _).trans ?_
  rw [Meaning.Memo.Chain.MemoChain.relate_apply]
  refine SFinite.bind_congr rfl fun t => ?_
  refine Eq.symm
    ((Meaning.Memo.Cache.chainRun_kernel (grade := .prob) m.sourceStep
        (Syntax.Core.Phrase.ret m.observe) (Meaning.Safe.ret ready.observe) ys _
        (Meaning.Memo.Chain.MemoChain.sourceAt s c x t)).trans
      ?_)
  rw [Meaning.Memo.Cache.chainKernel_attach]
  rfl

/-- The target, which carries a keyed cache and draws the table after the
chain, has the source's global meaning. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.memChain_law (ys : List input)
    (ready : Meaning.Memo.Chain.MemoChain.Ready m ys) :
    Meaning.Safe.Meaning.meaning (m.target ys) (Meaning.Memo.Chain.MemoChain.target_safe ready) =
      Meaning.Safe.Meaning.meaning (m.source ys)
        (Meaning.Memo.Chain.MemoChain.source_safe ready) := by
  refine Hom.ext fun x => ?_
  have start : ∀ point,
      Meaning.Memo.Chain.MemoChain.targetRun ready m.targetTail
          (Meaning.Memo.Chain.MemoChain.targetTail_safe ready)
          ((point, (Meaning.FirstOrder.List.encode (element := .product .nat result) [])), x) =
        SFinite.bindContext
          (Hom.constant _ _
            (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space (.arrow .nat result))
              (Meaning.Space.Countable.memValue .nat ready.firstOrder
                (Meaning.Safe.Meaning.meaning m.body ready.body) x)))
          (Meaning.Memo.Chain.MemoChain.afterKernel (Meaning.Memo.Chain.MemoChain.sourceRun ready)
            [] x)
          point := by
    intro point
    rw [Meaning.Memo.Chain.MemoChain.targetRun_law, SFinite.bindContext_apply]
    exact SFinite.bind_congr rfl fun _ => rfl
  refine (Meaning.Memo.Cache.chain_embed m.targetStep m.targetTail
      (Meaning.Memo.Chain.MemoChain.targetTail_safe ready) ys
      (Meaning.Memo.Chain.MemoChain.steps_safe ready) m.targetStart
      (Meaning.Memo.Chain.MemoChain.targetStart_safe ready)
      (Meaning.Memo.Chain.MemoChain.targetChain_safe ready) x
      (Meaning.Memo.Chain.MemoChain.target_safe ready)).trans
    ?_
  rw [Meaning.Memo.Chain.MemoChain.targetStart_bind ready x]
  refine (SFinite.bind_congr rfl start).trans ?_
  rw [SFinite.bind_comm]
  have chained : Meaning.Safe
      (Syntax.Core.Phrase.bind (left := .sfin) (right := .prob)
        (Meaning.FirstOrder.MemoCache.chainCode m.sourceStep ys (m.start.weaken _))
        (Syntax.Core.Phrase.ret m.observe))
      Measure.Set.univ :=
    Meaning.Safe.bind (Meaning.Memo.Chain.MemoChain.sourceChain_safe ready)
      (Meaning.Safe.ret ready.observe)
  refine Eq.trans ?_
    (Meaning.Safe.Meaning.bind_embed_everywhere (left := .prob) (right := .sfin) _ _
      (Meaning.Memo.Chain.MemoChain.source_safe ready)
      (Meaning.Memo.Chain.MemoChain.table_safe ready) chained x).symm
  rw [Meaning.Safe.Values.mem_firstOrder .nat m.body ready.body ready.firstOrder]
  refine SFinite.bind_congr rfl fun t => ?_
  rw [SFinite.bindContext_apply]
  show _ = Meaning.Space.Monad.Laws.embed (Syntax.Type.Grade.join .sfin .prob)
      (Meaning.Space.Types.space observed)
      (Meaning.Safe.Meaning.meaning
        (Syntax.Core.Phrase.bind (left := .sfin) (right := .prob)
          (Meaning.FirstOrder.MemoCache.chainCode m.sourceStep ys (m.start.weaken _))
          (Syntax.Core.Phrase.ret m.observe))
        chained (t, x))
  rw [Meaning.Memo.Cache.chain_embed m.sourceStep (Syntax.Core.Phrase.ret m.observe)
      (Meaning.Safe.ret ready.observe) ys (Meaning.Memo.Chain.MemoChain.sourceSteps_safe ready)
      (m.start.weaken _) (Meaning.Safe.rename _ _ ready.start)
      (Meaning.Memo.Chain.MemoChain.sourceChain_safe ready) (t, x)]
  exact SFinite.bind_congr
    (Meaning.Safe.Meaning.rename_at m.start ready.start (Syntax.Binding.Renaming.weaken _) _ (t, x)
      x fun _ => rfl).symm
    fun point =>
      congrArg (fun table => Meaning.Memo.Chain.MemoChain.sourceRun ready (point, (table, x)))
        (Meaning.Memo.Cache.overlay_nil t)

end MemoChain

end RePPL.Ch.HigherOrder
