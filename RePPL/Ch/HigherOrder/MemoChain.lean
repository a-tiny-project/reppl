import RePPL.Ch.HigherOrder.MemoChain.Cache
import Trust.Claim

set_option autoImplicit false

/-!
# A memo table carried across a chain

`MemoChain.source` draws a memo table over the naturals, runs a chain of steps
that each choose a key, read the table there and continue, and observes the
final state with the table. `MemoChain.target` draws no table before the
chain. Its state carries a keyed cache, a list of key and value entries in
first-access order. A step looks its key up once: a hit returns the cached
value, and a miss draws the body at the key and appends the entry. After the
chain the target draws the table and observes it through the cache.

`memChain_law` proves that the two programs have one law, for any keys in any
order. A miss is exact because everything after it reads the table at the
missed key only through the new entry, so the table's value there can be drawn
fresh (`lazyRead`). The target still draws the table after the chain, for the
observation.

The body, the key choice and the continuation see the table only through the
one read, as their contexts enforce. A chain of `n` steps does `O(n²)` cache
work. The generated code is one step per input, whatever the number of keys.
-/

namespace RePPL.Ch.HigherOrder

open Problib Problib.QuasiBorel

/-! ### The checked view -/

/-- A memo table over the naturals read across a chain. `body` draws the
table's value at a key, `start` the first state, `choose` a step's key with
auxiliary data from the state, and `next` the following state from the value
read and the choice. None of them sees the table. `observe` reads the final
state and the table. -/
structure MemoChain (context : Ctx) (input : Type) (aux result state observed : Ty) where
  body : Code (.nat :: context) .prob result
  start : Code context .sfin state
  choose : input → Code (state :: context) .sfin (.product .nat aux)
  next : input → Code (result :: .product .nat aux :: state :: context) .sfin state
  observe : Val (state :: .arrow .nat result :: context) observed

/-- The state and cache the target carries. -/
abbrev Carried (state result : Ty) : Ty := .product state (cacheTy result)

namespace MemoChain

variable {context : Ctx} {input : Type} {aux result state observed : Ty}
  (m : MemoChain context input aux result state observed)

/-- A substitution that sends the head to `first` and the rest along `rest`. -/
def consSubst {source target : Ctx} {bound : Ty} (first : Val target bound)
    (rest : Ch.Substitution source target) : Ch.Substitution (bound :: source) target
  | _, .head => first
  | _, .tail boundVar => rest boundVar

/-- Interpretability of a substitution's images, variable by variable. -/
local macro "images" : tactic => `(tactic| exact fun _ => by
  repeat' first | trivial | exact overlayAt_interpretable trivial trivial | cases ‹Var _ _›)

/-- Agreement of a substitution or renaming with an environment, variable by
variable: split the variable until each case holds by `rfl`. -/
local macro "agree" : tactic => `(tactic|
  repeat' first | rfl | exact overlayAt_eq _ _ (by trivial) (by trivial) _ _ | cases ‹Var _ _›)

/-- Read the table at the chosen key and continue. -/
def sourceRead (y : input) :
    Code (.product .nat aux :: state :: .arrow .nat result :: context) .sfin state :=
  Phrase.bind (left := .prob) (right := .sfin)
    (.ret (.app (.var (.tail (.tail .head))) (.projectFirst (.var .head))))
    ((m.next y).rename (Renaming.lift (Renaming.lift (Renaming.lift (Renaming.weaken _)))))

/-- One source step: choose a key, read the table there, continue. -/
def sourceStep (y : input) : Code (state :: .arrow .nat result :: context) .sfin state :=
  Phrase.bind (left := .sfin) (right := .sfin)
    ((m.choose y).rename (Renaming.lift (Renaming.weaken _))) (m.sourceRead y)

/-- Draw the table, run the chain, and observe the final state and the table. -/
def source (ys : List input) : Code context .sfin observed :=
  Phrase.bind (left := .prob) (right := .sfin) (.mem .nat m.body)
    (Phrase.bind (left := .sfin) (right := .prob) (chainCode m.sourceStep ys (m.start.weaken _))
      (.ret m.observe))

/-- `choose` reads the state from the carried pair. -/
def chooseSubst : Ch.Substitution (state :: context) (Carried state result :: context) :=
  consSubst (.projectFirst (.var .head)) fun boundVar => .var (.tail boundVar)

/-- On a miss the body reads the chosen key. -/
def bodySubst :
    Ch.Substitution (.nat :: context) (.unit :: .product .nat aux :: Carried state result :: context) :=
  consSubst (.projectFirst (.var (.tail .head))) fun boundVar => .var (.tail (.tail (.tail boundVar)))

/-- `next` reads the value from the read's pair and the state from the carried
pair. -/
def nextSubst :
    Ch.Substitution (result :: .product .nat aux :: state :: context)
      (.product result (cacheTy result) :: .product .nat aux :: Carried state result :: context) :=
  consSubst (.projectFirst (.var .head)) (consSubst (.var (.tail .head))
    (consSubst (.projectFirst (.var (.tail (.tail .head))))
      fun boundVar => .var (.tail (.tail (.tail boundVar)))))

/-- The observation reads the table through the carried cache. -/
def tailSubst :
    Ch.Substitution (state :: .arrow .nat result :: context)
      (.arrow .nat result :: Carried state result :: context) :=
  consSubst (.projectFirst (.var (.tail .head)))
    (consSubst (overlayAt (.projectSecond (.var (.tail .head))) (.var .head))
      fun boundVar => .var (.tail (.tail boundVar)))

/-- One lookup of the chosen key: the cached value and the unchanged cache on a
hit, a fresh draw of the body and the extended cache on a miss. -/
def targetRead :
    Code (.product .nat aux :: Carried state result :: context) .prob
      (.product result (cacheTy result)) :=
  .sumCases (lookupAt (.projectFirst (.var .head)) (.projectSecond (.var (.tail .head))))
    (.ret (.pair (.var .head) (.projectSecond (.var (.tail (.tail .head))))))
    (Phrase.bind (left := .prob) (right := .prob) (m.body.subst bodySubst)
      (.ret (.pair (.var .head) (appendAt (.projectSecond (.var (.tail (.tail (.tail .head)))))
        (.pair (.projectFirst (.var (.tail (.tail .head)))) (.var .head))))))

/-- Continue from the value read, carrying the cache the read left. -/
def targetCont (y : input) :
    Code (.product result (cacheTy result) :: .product .nat aux :: Carried state result :: context)
      .sfin (Carried state result) :=
  Phrase.bind (left := .sfin) (right := .prob) ((m.next y).subst nextSubst)
    (.ret (.pair (.var .head) (.projectSecond (.var (.tail .head)))))

/-- One target step: choose a key, read it through the cache, continue. -/
def targetStep (y : input) : Code (Carried state result :: context) .sfin (Carried state result) :=
  Phrase.bind (left := .sfin) (right := .sfin) ((m.choose y).subst chooseSubst)
    (Phrase.bind (left := .prob) (right := .sfin) m.targetRead (m.targetCont y))

/-- The first state with the empty cache. -/
def targetStart : Code context .sfin (Carried state result) :=
  Phrase.bind (left := .sfin) (right := .prob) m.start (.ret (.pair (.var .head) .listNil))

/-- Draw the table after the chain and observe it through the cache. -/
def targetTail : Code (Carried state result :: context) .prob observed :=
  Phrase.bind (left := .prob) (right := .prob) ((Phrase.mem .nat m.body).weaken _)
    (.ret (m.observe.subst tailSubst))

/-- Run the chain with the cache, then draw the table and observe. -/
def target (ys : List input) : Code context .sfin observed :=
  Phrase.bind (left := .sfin) (right := .prob) (chainCode m.targetStep ys m.targetStart) m.targetTail

/-- The constituents the interpretation reads along `ys`. -/
structure Ready (ys : List input) : Prop where
  body : Interpretable m.body
  firstOrder : Semantics.FirstOrder result
  start : Interpretable m.start
  choose : ∀ y ∈ ys, Interpretable (m.choose y)
  next : ∀ y ∈ ys, Interpretable (m.next y)
  observe : Interpretable m.observe

variable {m}

theorem Ready.tail {y : input} {ys : List input} (ready : m.Ready (y :: ys)) : m.Ready ys :=
  ⟨ready.body, ready.firstOrder, ready.start, fun z member => ready.choose z (List.Mem.tail _ member),
    fun z member => ready.next z (List.Mem.tail _ member), ready.observe⟩

variable (m)

theorem chooseImages :
    SubstitutionInterpretable (chooseSubst (context := context) (state := state) (result := result)) := by images

theorem bodyImages : SubstitutionInterpretable
    (bodySubst (context := context) (aux := aux) (state := state) (result := result)) := by images

theorem nextImages : SubstitutionInterpretable
    (nextSubst (context := context) (aux := aux) (state := state) (result := result)) := by images

theorem tailImages :
    SubstitutionInterpretable (tailSubst (context := context) (state := state) (result := result)) := by images

theorem sourceRead_interpretable {y : input} (nextI : Interpretable (m.next y)) :
    Interpretable (m.sourceRead y) :=
  ⟨⟨trivial, trivial⟩, nextI.rename _⟩

theorem sourceStep_interpretable {y : input} (chooseI : Interpretable (m.choose y))
    (nextI : Interpretable (m.next y)) : Interpretable (m.sourceStep y) :=
  ⟨chooseI.rename _, m.sourceRead_interpretable nextI⟩

theorem targetRead_interpretable (bodyI : Interpretable m.body) : Interpretable m.targetRead :=
  ⟨lookupAt_interpretable trivial trivial, ⟨trivial, trivial⟩, bodyI.subst _ bodyImages, trivial,
    appendAt_interpretable trivial ⟨trivial, trivial⟩⟩

theorem targetCont_interpretable {y : input} (nextI : Interpretable (m.next y)) :
    Interpretable (m.targetCont y) :=
  ⟨nextI.subst _ nextImages, trivial, trivial⟩

theorem targetStep_interpretable {y : input} (bodyI : Interpretable m.body)
    (chooseI : Interpretable (m.choose y)) (nextI : Interpretable (m.next y)) :
    Interpretable (m.targetStep y) :=
  ⟨chooseI.subst _ chooseImages, m.targetRead_interpretable bodyI, m.targetCont_interpretable nextI⟩

variable {m}

theorem source_interpretable {ys : List input} (ready : m.Ready ys) : Interpretable (m.source ys) :=
  ⟨Interpretable.mem_firstOrder .nat ready.body ready.firstOrder,
    chainCode_interpretable m.sourceStep ys _ (ready.start.rename _)
      (fun y member => m.sourceStep_interpretable (ready.choose y member) (ready.next y member)),
    ready.observe⟩

theorem targetStart_interpretable {ys : List input} (ready : m.Ready ys) :
    Interpretable m.targetStart :=
  ⟨ready.start, trivial, trivial⟩

theorem targetTail_interpretable {ys : List input} (ready : m.Ready ys) :
    Interpretable m.targetTail :=
  ⟨Interpretable.rename (phrase := Phrase.mem .nat m.body)
      (Interpretable.mem_firstOrder .nat ready.body ready.firstOrder) _,
    ready.observe.subst _ tailImages⟩

theorem steps_interpretable {ys : List input} (ready : m.Ready ys) :
    ∀ y ∈ ys, Interpretable (m.targetStep y) :=
  fun y member => m.targetStep_interpretable ready.body (ready.choose y member) (ready.next y member)

theorem target_interpretable {ys : List input} (ready : m.Ready ys) : Interpretable (m.target ys) :=
  ⟨chainCode_interpretable m.targetStep ys _ (targetStart_interpretable ready)
      (steps_interpretable ready),
    targetTail_interpretable ready⟩

/-! ### Semantics of one step -/

/-- The source steps after the table is drawn, observing at the end. -/
noncomputable def sourceRun {ys : List input} (ready : m.Ready ys) :
    Hom (environment (state :: .arrow .nat result :: context)) (SFinite.object (space observed)) :=
  chainRun (grade := .prob) m.sourceStep (Phrase.ret m.observe) ready.observe ys fun y member =>
    m.sourceStep_interpretable (ready.choose y member) (ready.next y member)

/-- The target steps followed by a tail. -/
noncomputable def targetRun {ys : List input} (ready : m.Ready ys) {grade : Grade}
    (tail : Code (Carried state result :: context) grade observed) (tailI : Interpretable tail) :
    Hom (environment (Carried state result :: context)) (SFinite.object (space observed)) :=
  chainRun m.targetStep tail tailI ys fun y member =>
    m.targetStep_interpretable ready.body (ready.choose y member) (ready.next y member)

/-- The source's state and context when the target holds a state and a cache,
as a morphism of the table. -/
noncomputable def sourceAt (s : (space state).Carrier) (c : Cache result)
    (x : (environment context).Carrier) :
    Hom (space (.arrow .nat result)) (environment (state :: .arrow .nat result :: context)) :=
  Space.pair (Hom.constant _ _ s)
    (Space.pair (overlayHom (Hom.constant _ _ c) (Hom.identity _)) (Hom.constant _ _ x))

/-- One source step at a state, table and context, followed by a kernel of
the new state: the choice, then the step at the table's value at the chosen
key, then the kernel. -/
theorem sourceStep_bind {y : input} (chooseI : Interpretable (m.choose y)) (nextI : Interpretable (m.next y))
    {codomain : Space SFinite.realSource} (s : (space state).Carrier) (t : (space (.arrow .nat result)).Carrier)
    (x : (environment context).Carrier) (after : Hom (space state) (SFinite.object codomain))
    (kernel : Hom (space (.product .nat aux)) (SFinite.object codomain))
    (spec : ∀ ka, kernel ka = SFinite.bind (interpret (m.next y) nextI (t ka.1, (ka, (s, x)))) after) :
    SFinite.bind (Laws.embed .sfin (space state)
        (interpret (m.sourceStep y) (m.sourceStep_interpretable chooseI nextI) (s, (t, x)))) after =
      SFinite.bind (interpret (m.choose y) chooseI (s, x)) kernel := by
  rw [show Laws.embed .sfin (space state)
        (interpret (m.sourceStep y) (m.sourceStep_interpretable chooseI nextI) (s, (t, x))) = _ from
      interpret_bind_embed (left := .sfin) (right := .sfin) _ (m.sourceRead y)
        (m.sourceStep_interpretable chooseI nextI) (s, (t, x)),
    SFinite.bind_assoc]
  refine SFinite.bind_congr (interpret_rename_at (m.choose y) chooseI (Renaming.lift (Renaming.weaken _)) _
    (s, (t, x)) (s, x) fun boundVar => by cases boundVar <;> rfl) fun ka => ?_
  rw [spec]
  refine (congrArg (SFinite.bind · _) (interpret_bind_embed (left := .prob) (right := .sfin)
    (.ret (.app (.var (.tail (.tail .head))) (.projectFirst (.var .head))))
    ((m.next y).rename (Renaming.lift (Renaming.lift (Renaming.lift (Renaming.weaken _)))))
    (m.sourceRead_interpretable nextI) (ka, (s, (t, x))))).trans
    ((SFinite.bind_assoc _ _ _).trans ?_)
  rw [interpret_ret_apply, Laws.embed_unit, SFinite.pure_bind]
  refine SFinite.bind_congr (interpret_rename_at (m.next y) nextI
    (Renaming.lift (Renaming.lift (Renaming.lift (Renaming.weaken _)))) _ _ _
    fun _ => by agree) fun _ => rfl

theorem sourceRun_cons {y : input} {ys : List input} (ready : m.Ready (y :: ys))
    (s : (space state).Carrier) (t : (space (.arrow .nat result)).Carrier)
    (x : (environment context).Carrier)
    (kernel : Hom (space (.product .nat aux)) (SFinite.object (space observed)))
    (spec : ∀ ka, kernel ka =
      SFinite.bind (interpret (m.next y) (ready.next y (List.Mem.head _)) (t ka.1, (ka, (s, x))))
        (Hom.comp (m.sourceRun ready.tail) (Space.pair (Hom.identity _) (Hom.constant _ _ (t, x))))) :
    m.sourceRun ready (s, (t, x)) =
      SFinite.bind (interpret (m.choose y) (ready.choose y (List.Mem.head _)) (s, x)) kernel :=
  (chainRun_cons (grade := .prob) m.sourceStep (Phrase.ret m.observe) ready.observe y ys _ (s, (t, x))).trans
    (m.sourceStep_bind (ready.choose y (List.Mem.head _)) (ready.next y (List.Mem.head _)) s t x
      (Space.curry (Hom.comp (m.sourceRun ready.tail) shiftHead) (s, (t, x))) kernel spec)

theorem chooseAgreement (s : (space state).Carrier) (c : Cache result)
    (x : (environment context).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (state :: context) ty),
      interpret (chooseSubst boundVar) (chooseImages boundVar) ((s, c), x) = lookup boundVar (s, x) := by
  intro _ _; agree

theorem bodyAgreement (ka : (space (.product .nat aux)).Carrier) (s : (space state).Carrier)
    (c : Cache result) (x : (environment context).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (.nat :: context) ty),
      interpret (bodySubst boundVar) (bodyImages boundVar) ((), (ka, ((s, c), x))) =
        lookup boundVar (ka.1, x) := by
  intro _ _; agree

theorem nextAgreement (vc : (space (.product result (cacheTy result))).Carrier)
    (ka : (space (.product .nat aux)).Carrier) (s : (space state).Carrier)
    (c : Cache result) (x : (environment context).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (result :: .product .nat aux :: state :: context) ty),
      interpret (nextSubst boundVar) (nextImages boundVar) (vc, (ka, ((s, c), x))) =
        lookup boundVar (vc.1, (ka, (s, x))) := by
  intro _ _; agree

theorem tailAgreement (s : (space state).Carrier) (c : Cache result)
    (x : (environment context).Carrier) (t : (space (.arrow .nat result)).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (state :: .arrow .nat result :: context) ty),
      interpret (tailSubst boundVar) (tailImages boundVar) (t, ((s, c), x)) =
        lookup boundVar (s, (overlay c t, x)) := by
  intro _ _; agree

/-- The read is a case on the cache's lookup of the chosen key. -/
theorem targetRead_apply (interpretable : Interpretable m.targetRead)
    (ka : (space (.product .nat aux)).Carrier) (s : (space state).Carrier)
    (c : Cache result) (x : (environment context).Carrier) :
    interpret m.targetRead interpretable (ka, ((s, c), x)) =
      Sum.elim (fun held => interpret _ interpretable.2.1 (held, (ka, ((s, c), x))))
        (fun empty => interpret _ interpretable.2.2 (empty, (ka, ((s, c), x))))
        (cacheRead c ka.1) := by
  have read : interpret _ interpretable.1 (ka, ((s, c), x)) = cacheRead c ka.1 :=
    interpret_lookupAt _ _ (by trivial) (by trivial) _ _
  refine (sumCases_apply (interpret _ interpretable.1) (interpret _ interpretable.2.1)
    (interpret _ interpretable.2.2) (ka, ((s, c), x))).trans ?_
  rw [read]
  cases cacheRead c ka.1 <;> rfl

/-- On a hit the read returns the cached value and leaves the cache. -/
theorem targetRead_hit (interpretable : Interpretable m.targetRead)
    (ka : (space (.product .nat aux)).Carrier) (s : (space state).Carrier)
    (c : Cache result) (x : (environment context).Carrier) {held : (space result).Carrier}
    (hit : cacheRead c ka.1 = .inl held) :
    Laws.embed .prob (space (.product result (cacheTy result)))
        (interpret m.targetRead interpretable (ka, ((s, c), x))) =
      SFinite.pure _ (held, c) := by
  rw [m.targetRead_apply, hit]
  exact Laws.embed_unit .prob _

/-- On a miss the read draws the body at the key and appends the entry. -/
theorem targetRead_miss (interpretable : Interpretable m.targetRead)
    (ka : (space (.product .nat aux)).Carrier) (s : (space state).Carrier)
    (c : Cache result) (x : (environment context).Carrier) (bodyI : Interpretable m.body)
    (miss : cacheRead c ka.1 = .inr ()) :
    Laws.embed .prob (space (.product result (cacheTy result)))
        (interpret m.targetRead interpretable (ka, ((s, c), x))) =
      SFinite.bind (Laws.embed .prob (space result) (interpret m.body bodyI (ka.1, x)))
        (Hom.comp (SFinite.unit _) (Space.pair (Hom.identity _) (appendHom c ka.1))) := by
  rw [m.targetRead_apply, miss]
  refine (interpret_bind_embed (left := .prob) (right := .prob) (m.body.subst bodySubst) _ _ _).trans
    (SFinite.bind_congr (congrArg (Laws.embed .prob (space result))
      (interpret_subst_at m.body bodyI bodySubst bodyImages _ _ (ka.1, x)
        (bodyAgreement ka s c x))) fun v => ?_)
  have append : interpret (appendAt (.projectSecond (.var (.tail (.tail (.tail .head)))))
        (.pair (.projectFirst (.var (.tail (.tail .head)))) (.var .head)) :
        Val (result :: .unit :: .product .nat aux :: Carried state result :: context) (cacheTy result))
      (appendAt_interpretable trivial ⟨trivial, trivial⟩) (v, ((), (ka, ((s, c), x)))) =
        appendHom c ka.1 v :=
    (interpret_appendAt (context := result :: .unit :: .product .nat aux :: Carried state result :: context)
      (.projectSecond (.var (.tail (.tail (.tail .head)))))
      (.pair (.projectFirst (.var (.tail (.tail .head)))) (.var .head)) trivial ⟨trivial, trivial⟩
      _ _).trans (appendHom_apply c ka.1 v).symm
  exact (Laws.embed_unit .prob _).trans (congrArg (fun cache : (space (cacheTy result)).Carrier =>
    SFinite.pure (space (.product result (cacheTy result)))
      ((v, cache) : (space (.product result (cacheTy result))).Carrier)) append)

/-- One target step is concentrated on a predicate when, at the choices its
choice is concentrated on, its continuation is, with the cache stepped there. -/
theorem targetStep_concentrated (bodyI : Interpretable m.body) (y : input)
    (chooseI : Interpretable (m.choose y)) (nextI : Interpretable (m.next y))
    (s : (space state).Carrier) (c : Cache result) (x : (environment context).Carrier)
    {good : (space (.product .nat aux)).Carrier → Prop}
    {after : (space (Carried state result)).Carrier → Prop}
    (chosen : SFinite.Concentrated (interpret (m.choose y) chooseI (s, x)) good)
    (continues : ∀ ka value, good ka → SFinite.Concentrated
      (interpret (m.next y) nextI (value, (ka, (s, x))))
      fun next => after (next, cacheStep c ka.1 value)) :
    SFinite.Concentrated (interpret (m.targetStep y)
      (m.targetStep_interpretable bodyI chooseI nextI) ((s, c), x)) after := by
  have stepI := m.targetStep_interpretable bodyI chooseI nextI
  rw [show interpret (m.targetStep y) stepI ((s, c), x) = _ from (interpret_bind_embed
    (left := .sfin) (right := .sfin) ((m.choose y).subst chooseSubst)
    (Phrase.bind (left := .prob) (right := .sfin) m.targetRead (m.targetCont y)) stepI
    ((s, c), x)).trans (congrArg (SFinite.bind · _) (interpret_subst_at (m.choose y) chooseI
      chooseSubst chooseImages _ _ (s, x) (chooseAgreement s c x)))]
  intro _ first second agree
  refine SFinite.concentrated_bind_on _ _ ?_ first second agree
  intro _ first second agree
  refine chosen first second fun ka here => agree ka ?_
  have rest : ∀ value kept, kept = cacheStep c ka.1 value → SFinite.Concentrated
      (interpret (m.targetCont y) stepI.2.2 ((value, kept), (ka, ((s, c), x)))) after := by
    intro value kept same; subst same
    rw [show interpret (m.targetCont y) stepI.2.2
        ((value, cacheStep c ka.1 value), (ka, ((s, c), x))) = _ from (interpret_bind_embed
      (left := .sfin) (right := .prob) ((m.next y).subst nextSubst)
      (.ret (.pair (.var .head) (.projectSecond (.var (.tail .head))))) stepI.2.2 _).trans
      (congrArg (SFinite.bind · _) (interpret_subst_at (m.next y) nextI nextSubst nextImages _ _ _
        (nextAgreement (value, cacheStep c ka.1 value) ka s c x)))]
    intro _ first second agree
    refine SFinite.concentrated_bind_on _ _ ?_ first second agree
    intro _ first second agree
    refine continues ka value here first second fun next held => agree next ?_
    show SFinite.Concentrated (Laws.embed .prob (space (Carried state result))
      (Laws.unit .prob _ (next, cacheStep c ka.1 value))) after
    rw [Laws.embed_unit]
    intro _ first second agree
    exact SFinite.concentrated_pure _ held first second agree
  show SFinite.Concentrated (interpret (Phrase.bind (left := .prob) (right := .sfin) m.targetRead
    (m.targetCont y)) stepI.2 (ka, ((s, c), x))) after
  rw [show interpret (Phrase.bind (left := .prob) (right := .sfin) m.targetRead (m.targetCont y))
      stepI.2 (ka, ((s, c), x)) = _ from interpret_bind_embed (left := .prob) (right := .sfin)
    m.targetRead (m.targetCont y) stepI.2 (ka, ((s, c), x))]
  intro _ first second agree
  refine SFinite.concentrated_bind_on _ _ ?_ first second agree
  intro _ first second agree
  cases hit : cacheRead c ka.1 with
  | inl held =>
      rw [m.targetRead_hit stepI.2.1 ka s c x hit]
      exact SFinite.concentrated_pure _ (@rest held c (cacheStep_hit held hit).symm) first second
        agree
  | inr empty =>
      cases empty; rw [m.targetRead_miss stepI.2.1 ka s c x bodyI hit]
      refine SFinite.concentrated_bind _ _ (fun value => ?_) first second agree
      intro _ first second agree
      exact SFinite.concentrated_pure _ (@rest value _ ((appendHom_apply c ka.1 value).trans
        (cacheStep_miss value hit).symm)) first second agree

/-- One target step at a state, cache and context, followed by a kernel of the
carried state: the choice's law, then on a hit the continuation at the cached
value with the cache unchanged, and on a miss a draw of the body at the key
followed by the continuation with the entry appended. -/
theorem targetStep_bind (bodyI : Interpretable m.body) {y : input} (chooseI : Interpretable (m.choose y))
    (nextI : Interpretable (m.next y)) {codomain : Space SFinite.realSource}
    (after : Hom (space (Carried state result)) (SFinite.object codomain))
    (s : (space state).Carrier) (c : Cache result) (x : (environment context).Carrier) :
    ∃ kernel : Hom (space (.product .nat aux)) (SFinite.object codomain),
      SFinite.bind (Laws.embed .sfin (space (Carried state result))
          (interpret (m.targetStep y) (m.targetStep_interpretable bodyI chooseI nextI) ((s, c), x))) after =
        SFinite.bind (interpret (m.choose y) chooseI (s, x)) kernel ∧
      ∀ ka : (space (.product .nat aux)).Carrier,
        (∀ held, cacheRead c ka.1 = .inl held →
          kernel ka = SFinite.bind (interpret (m.next y) nextI (held, (ka, (s, x))))
            (Hom.comp after (Space.pair (Hom.identity _) (Hom.constant _ _ c)))) ∧
        (cacheRead c ka.1 = .inr () →
          ∃ drawn : Hom (space result) (SFinite.object codomain),
            kernel ka = SFinite.bind
              (Laws.embed .prob (space result) (interpret m.body bodyI (ka.1, x))) drawn ∧
            ∀ v, drawn v = SFinite.bind (interpret (m.next y) nextI (v, (ka, (s, x))))
              (Hom.comp after (Space.pair (Hom.identity _)
                (Hom.constant _ _ (c ++ ([(ka.1, v)] : Cache result)))))) := by
  have readI := m.targetRead_interpretable bodyI
  have contI := m.targetCont_interpretable nextI
  -- The continuation after the read, at the value read and the cache it leaves.
  have continue_ : ∀ (ka : (space (.product .nat aux)).Carrier)
      (vc : (space (.product result (cacheTy result))).Carrier),
      SFinite.bind (Laws.embed (Grade.join .sfin .prob) (space (Carried state result))
          (interpret (m.targetCont y) contI (vc, (ka, ((s, c), x))))) after =
        SFinite.bind (interpret (m.next y) nextI (vc.1, (ka, (s, x))))
          (Hom.comp after (Space.pair (Hom.identity _) (Hom.constant _ _ vc.2))) := by
    intro ka vc
    refine (congrArg (SFinite.bind · _) (interpret_bind_embed (left := .sfin) (right := .prob)
      ((m.next y).subst nextSubst) (.ret (.pair (.var .head) (.projectSecond (.var (.tail .head)))))
      contI (vc, (ka, ((s, c), x))))).trans ((SFinite.bind_assoc _ _ _).trans ?_)
    refine SFinite.bind_congr (interpret_subst_at (m.next y) nextI nextSubst nextImages _ _ _
      (nextAgreement vc ka s c x)) fun point => (extend_ret_apply _ _ _ _ point).trans rfl
  refine ⟨Hom.comp (SFinite.extend after)
    (Hom.comp (Laws.embed .sfin (space (Carried state result)))
      (Hom.comp (interpret (Phrase.bind (left := .prob) (right := .sfin) m.targetRead (m.targetCont y))
        ⟨readI, contI⟩) (Space.pair (Hom.identity _) (Hom.constant _ _ ((s, c), x))))),
    ?_, fun ka => ⟨fun held hit => ?_, fun miss => ?_⟩⟩
  · refine (congrArg (SFinite.bind · _) (interpret_bind_embed (left := .sfin) (right := .sfin)
      ((m.choose y).subst chooseSubst) (Phrase.bind (left := .prob) (right := .sfin) m.targetRead
        (m.targetCont y)) (m.targetStep_interpretable bodyI chooseI nextI) ((s, c), x))).trans
      ((SFinite.bind_assoc _ _ _).trans ?_)
    exact congrArg (SFinite.bind · _)
      (interpret_subst_at (m.choose y) chooseI chooseSubst chooseImages _ _ (s, x)
        (chooseAgreement s c x))
  · show SFinite.bind (Laws.embed (Grade.join .prob .sfin) (space (Carried state result))
      (interpret (Phrase.bind (left := .prob) (right := .sfin) m.targetRead (m.targetCont y))
        ⟨readI, contI⟩ (ka, ((s, c), x)))) _ = _
    refine (congrArg (SFinite.bind · _) (interpret_bind_embed (left := .prob) (right := .sfin)
      m.targetRead (m.targetCont y) ⟨readI, contI⟩ (ka, ((s, c), x)))).trans
      ((SFinite.bind_assoc _ _ _).trans ?_)
    refine (congrArg (SFinite.bind · _) (m.targetRead_hit readI ka s c x hit)).trans
      ((SFinite.pure_bind _ _).trans ?_)
    exact continue_ ka (held, c)
  · refine ⟨Hom.comp (SFinite.extend (Hom.comp (SFinite.extend after)
        (Hom.comp (Laws.embed .sfin (space (Carried state result)))
          (Hom.comp (interpret (m.targetCont y) contI)
            (Space.pair (Hom.identity _) (Hom.constant _ _ (ka, ((s, c), x))))))))
      (Hom.comp (SFinite.unit _) (Space.pair (Hom.identity _) (appendHom c ka.1))), ?_, fun v => ?_⟩
    · show SFinite.bind (Laws.embed (Grade.join .prob .sfin) (space (Carried state result))
        (interpret (Phrase.bind (left := .prob) (right := .sfin) m.targetRead (m.targetCont y))
          ⟨readI, contI⟩ (ka, ((s, c), x)))) _ = _
      refine (congrArg (SFinite.bind · _) (interpret_bind_embed (left := .prob) (right := .sfin)
        m.targetRead (m.targetCont y) ⟨readI, contI⟩ (ka, ((s, c), x)))).trans
        ((SFinite.bind_assoc _ _ _).trans ?_)
      exact (congrArg (SFinite.bind · _) (m.targetRead_miss readI ka s c x bodyI miss)).trans
        (SFinite.bind_assoc _ _ _)
    · refine (extend_unit_apply _ _ v).trans ((continue_ ka _).trans ?_)
      exact congrArg (fun cache => SFinite.bind (interpret (m.next y) nextI (v, (ka, (s, x))))
          (Hom.comp after (Space.pair (Hom.identity _) (Hom.constant _ _ cache))))
        (appendHom_apply c ka.1 v)

/-- One target step: the choice's law, then on a hit the continuation at the
cached value with the cache unchanged, and on a miss a draw of the body at the
key followed by the continuation with the entry appended. -/
theorem targetRun_cons {y : input} {ys : List input} (ready : m.Ready (y :: ys)) {grade : Grade}
    (tail : Code (Carried state result :: context) grade observed) (tailI : Interpretable tail)
    (s : (space state).Carrier) (c : Cache result) (x : (environment context).Carrier) :
    ∃ kernel : Hom (space (.product .nat aux)) (SFinite.object (space observed)),
      m.targetRun ready tail tailI ((s, c), x) =
        SFinite.bind (interpret (m.choose y) (ready.choose y (List.Mem.head _)) (s, x)) kernel ∧
      ∀ ka : (space (.product .nat aux)).Carrier,
        (∀ held, cacheRead c ka.1 = .inl held →
          kernel ka = SFinite.bind
            (interpret (m.next y) (ready.next y (List.Mem.head _)) (held, (ka, (s, x))))
            (Hom.comp (m.targetRun ready.tail tail tailI)
              (Space.pair (Space.pair (Hom.identity _) (Hom.constant _ _ c)) (Hom.constant _ _ x)))) ∧
        (cacheRead c ka.1 = .inr () →
          ∃ drawn : Hom (space result) (SFinite.object (space observed)),
            kernel ka = SFinite.bind
              (Laws.embed .prob (space result) (interpret m.body ready.body (ka.1, x))) drawn ∧
            ∀ v, drawn v = SFinite.bind
              (interpret (m.next y) (ready.next y (List.Mem.head _)) (v, (ka, (s, x))))
              (Hom.comp (m.targetRun ready.tail tail tailI)
                (Space.pair (Space.pair (Hom.identity _)
                  (Hom.constant _ _ (c ++ ([(ka.1, v)] : Cache result)))) (Hom.constant _ _ x)))) := by
  obtain ⟨kernel, run, spec⟩ := m.targetStep_bind ready.body (ready.choose y (List.Mem.head _))
    (ready.next y (List.Mem.head _))
    (Space.curry (Hom.comp (m.targetRun ready.tail tail tailI) shiftHead) ((s, c), x)) s c x
  exact ⟨kernel, (chainRun_cons m.targetStep tail tailI y ys _ ((s, c), x)).trans run, spec⟩

theorem targetTail_apply {ys : List input} (ready : m.Ready ys)
    (interpretable : Interpretable m.targetTail) (s : (space state).Carrier)
    (c : Cache result) (x : (environment context).Carrier) :
    Laws.embed .prob (space observed) (interpret m.targetTail interpretable ((s, c), x)) =
      SFinite.bind (Laws.embed .prob (space (.arrow .nat result))
          (memValue .nat ready.firstOrder (interpret m.body ready.body) x))
        (Hom.comp (SFinite.unit _) (Hom.comp (interpret m.observe ready.observe) (sourceAt s c x))) :=
  (interpret_bind_embed (left := .prob) (right := .prob) _ _ interpretable _).trans (SFinite.bind_congr
    (congrArg (Laws.embed .prob (space (.arrow .nat result)))
      (interpret_rename_at (Phrase.mem .nat m.body)
        (Interpretable.mem_firstOrder .nat ready.body ready.firstOrder)
        (Renaming.weaken _) _ _ x fun _ => rfl))
    fun t => (Laws.embed_unit .prob _).trans (congrArg (SFinite.pure _)
      (interpret_subst_at m.observe ready.observe tailSubst tailImages _ _ _
        (tailAgreement s c x t))))

theorem targetStart_bind {ys : List input} (ready : m.Ready ys) (x : (environment context).Carrier)
    (kernel : Hom (space (Carried state result)) (SFinite.object (space observed))) :
    SFinite.bind (interpret m.targetStart (targetStart_interpretable ready) x) kernel =
      SFinite.bind (interpret m.start ready.start x)
        (Hom.comp kernel (Space.pair (Hom.identity _) (Hom.constant _ _ []))) := by
  rw [show interpret m.targetStart (targetStart_interpretable ready) x = _ from
    interpret_bind_embed (left := .sfin) (right := .prob) _ _ (targetStart_interpretable ready) x,
    SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun point => ?_
  rw [extend_ret_apply]
  rfl

/-! ### The law -/

/-- The source after a read, as a kernel of the new state and the table. -/
noncomputable def afterKernel {codomain : Space SFinite.realSource}
    (tail : Hom (environment (state :: .arrow .nat result :: context)) (SFinite.object codomain))
    (cache : Cache result) (x : (environment context).Carrier) :
    Hom (Space.product (space state) (space (.arrow .nat result))) (SFinite.object codomain) :=
  Hom.comp tail (Space.pair (Space.first _ _) (Space.pair
    (overlayHom (Hom.constant _ _ cache) (Space.second _ _)) (Hom.constant _ _ x)))

/-- A source step after the choice, as a kernel of the choice and the table. -/
noncomputable def readKernel {codomain : Space SFinite.realSource}
    (next : Hom (environment (result :: .product .nat aux :: state :: context))
      (SFinite.object (space state)))
    (tail : Hom (environment (state :: .arrow .nat result :: context)) (SFinite.object codomain))
    (s : (space state).Carrier) (c : Cache result) (x : (environment context).Carrier) :
    Hom (Space.product (space (.product .nat aux)) (space (.arrow .nat result)))
      (SFinite.object codomain) :=
  SFinite.bindContext
    (Hom.comp next (Space.pair (Hom.comp (Space.evaluate (space .nat) (space result))
        (Space.pair (overlayHom (Hom.constant _ _ c) (Space.second _ _))
          (Hom.comp (Space.first (space .nat) (space aux)) (Space.first _ _))))
      (Space.pair (Space.first _ _) (Hom.constant _ _ (s, x)))))
    (Hom.comp tail (Space.pair (Space.second _ _) (Space.pair
      (overlayHom (Hom.constant _ _ c) (Hom.comp (Space.second _ _) (Space.first _ _)))
      (Hom.constant _ _ x))))

/-- A source step after a fresh value at the chosen key, as a kernel of the
value and the table. -/
noncomputable def freshKernel {codomain : Space SFinite.realSource}
    (next : Hom (environment (result :: .product .nat aux :: state :: context))
      (SFinite.object (space state)))
    (tail : Hom (environment (state :: .arrow .nat result :: context)) (SFinite.object codomain))
    (c : Cache result) (ka : (space (.product .nat aux)).Carrier) (s : (space state).Carrier)
    (x : (environment context).Carrier) :
    Hom (Space.product (space result) (space (.arrow .nat result))) (SFinite.object codomain) :=
  SFinite.bindContext
    (Hom.comp next (Space.pair (Space.first _ _) (Hom.constant _ _ (ka, (s, x)))))
    (Hom.comp tail (Space.pair (Space.second _ _) (Space.pair
      (overlayHom (Hom.comp (appendHom c ka.1) (Hom.comp (Space.first _ _) (Space.first _ _)))
        (Hom.comp (Space.second _ _) (Space.first _ _)))
      (Hom.constant _ _ x))))

theorem readKernel_apply {codomain : Space SFinite.realSource}
    (next : Hom (environment (result :: .product .nat aux :: state :: context))
      (SFinite.object (space state)))
    (tail : Hom (environment (state :: .arrow .nat result :: context)) (SFinite.object codomain))
    (s : (space state).Carrier) (c : Cache result) (x : (environment context).Carrier)
    (ka : (space (.product .nat aux)).Carrier) (t : (space (.arrow .nat result)).Carrier) :
    readKernel next tail s c x (ka, t) =
      SFinite.bind (next (overlay c t ka.1, (ka, (s, x))))
        (Hom.comp (afterKernel tail c x) (Space.pair (Hom.identity _) (Hom.constant _ _ t))) :=
  (SFinite.bindContext_apply _ _ _).trans (SFinite.bind_congr rfl fun _ => rfl)

theorem freshKernel_apply {codomain : Space SFinite.realSource}
    (next : Hom (environment (result :: .product .nat aux :: state :: context))
      (SFinite.object (space state)))
    (tail : Hom (environment (state :: .arrow .nat result :: context)) (SFinite.object codomain))
    (c : Cache result) (ka : (space (.product .nat aux)).Carrier) (s : (space state).Carrier)
    (x : (environment context).Carrier) (v : (space result).Carrier)
    (t : (space (.arrow .nat result)).Carrier) :
    freshKernel next tail c ka s x (v, t) =
      SFinite.bind (next (v, (ka, (s, x))))
        (Hom.comp (afterKernel tail (c ++ ([(ka.1, v)] : Cache result)) x)
          (Space.pair (Hom.identity _) (Hom.constant _ _ t))) :=
  (SFinite.bindContext_apply _ _ _).trans (SFinite.bind_congr rfl fun point =>
    congrArg (fun cache => tail (point, (overlay cache t, x))) (appendHom_apply c ka.1 v))

/-- The source's state, table and context for a target's state, cache and
context: the table drawn from the memoizer and read through the cache. -/
noncomputable def relate (bodyI : Interpretable m.body) (firstOrder : Semantics.FirstOrder result) :
    Hom (environment (Carried state result :: context))
      (SFinite.object (environment (state :: .arrow .nat result :: context))) :=
  SFinite.bindContext
    (Hom.comp (Laws.embed .prob (space (.arrow .nat result)))
      (Hom.comp (memValue .nat firstOrder (interpret m.body bodyI)) (Space.second _ _)))
    (Hom.comp (SFinite.unit _) (Space.pair
      (Hom.comp (Space.first _ _) (Hom.comp (Space.first _ _) (Space.first _ _)))
      (Space.pair (overlayHom (Hom.comp (Space.second _ _) (Hom.comp (Space.first _ _) (Space.first _ _)))
          (Space.second _ _))
        (Hom.comp (Space.second _ _) (Space.first _ _)))))

theorem relate_apply (bodyI : Interpretable m.body) (firstOrder : Semantics.FirstOrder result)
    (s : (space state).Carrier) (c : Cache result) (x : (environment context).Carrier)
    {codomain : Space SFinite.realSource}
    (kernel : Hom (environment (state :: .arrow .nat result :: context)) (SFinite.object codomain)) :
    SFinite.bind (m.relate bodyI firstOrder ((s, c), x)) kernel =
      SFinite.bind (Laws.embed .prob (space (.arrow .nat result))
          (memValue .nat firstOrder (interpret m.body bodyI) x))
        (Hom.comp kernel (sourceAt s c x)) := by
  rw [relate, SFinite.bindContext_apply, SFinite.bind_assoc]
  exact SFinite.bind_congr rfl fun _ => SFinite.pure_bind _ _

theorem relate_eq (bodyI : Interpretable m.body) (firstOrder : Semantics.FirstOrder result)
    (s : (space state).Carrier) (c : Cache result) (x : (environment context).Carrier) :
    m.relate bodyI firstOrder ((s, c), x) =
      SFinite.bind (Laws.embed .prob (space (.arrow .nat result))
          (memValue .nat firstOrder (interpret m.body bodyI) x))
        (Hom.comp (SFinite.unit _) (sourceAt s c x)) :=
  (SFinite.bind_unit _).symm.trans (m.relate_apply bodyI firstOrder s c x _)

/-- One cached step commutes with drawing the table: a target step followed by
the table read through the new cache is the table read through the old cache
followed by the source step. A miss is exact because the source reads the
table at the missed key only there (`lazyRead`). -/
theorem targetStep_fusion (bodyI : Interpretable m.body) (firstOrder : Semantics.FirstOrder result)
    {y : input} (chooseI : Interpretable (m.choose y)) (nextI : Interpretable (m.next y))
    (point : (environment (Carried state result :: context)).Carrier) :
    SFinite.bind (chainStep (m.targetStep y) (m.targetStep_interpretable bodyI chooseI nextI) point)
        (m.relate bodyI firstOrder) =
      SFinite.bind (m.relate bodyI firstOrder point)
        (chainStep (m.sourceStep y) (m.sourceStep_interpretable chooseI nextI)) := by
  obtain ⟨⟨s, c⟩, x⟩ := point
  change Cache result at c
  rw [chainStep_apply, relate_apply]
  obtain ⟨kernel, run, spec⟩ := m.targetStep_bind bodyI chooseI nextI
    (Space.curry (Hom.comp (m.relate bodyI firstOrder) shiftHead) ((s, c), x)) s c x
  have source := SFinite.unit (environment (state :: .arrow .nat result :: context))
  -- The table read through a cache after a state, against the step's draws.
  have continue_ : ∀ (cache : Cache result) (next : SFinite.Law (space state)),
      SFinite.bind next (Hom.comp (Space.curry (Hom.comp (m.relate bodyI firstOrder) shiftHead) ((s, c), x))
          (Space.pair (Hom.identity _) (Hom.constant _ _ cache))) =
        SFinite.bind (Laws.embed .prob (space (.arrow .nat result))
            (memValue .nat firstOrder (interpret m.body bodyI) x))
          (SFinite.bindContext (Hom.constant _ _ next)
            (Hom.comp (afterKernel (SFinite.unit _) cache x) (Space.swap _ _))) := by
    intro cache next
    rw [← SFinite.bind_comm]
    refine SFinite.bind_congr rfl fun point => ?_
    show m.relate bodyI firstOrder ((point, cache), x) = _
    rw [relate_eq, SFinite.bindContext_apply]
    exact SFinite.bind_congr rfl fun _ => rfl
  rw [run]
  refine Laws.bind_exchange _ _ (readKernel (Hom.comp (Laws.embed .sfin (space state))
    (interpret (m.next y) nextI)) (SFinite.unit _) s c x) kernel _ (fun ka => ?_) (fun t => ?_)
  · obtain ⟨hitCase, missCase⟩ := spec ka
    cases read : cacheRead c ka.1 with
    | inl held =>
        rw [hitCase held read, continue_ c]
        refine SFinite.bind_congr rfl fun t => ?_
        rw [SFinite.bindContext_apply]
        show _ = readKernel (Hom.comp (Laws.embed .sfin (space state))
          (interpret (m.next y) nextI)) (SFinite.unit _) s c x (ka, t)
        rw [readKernel_apply]
        exact SFinite.bind_congr (congrArg (fun v => interpret (m.next y) nextI (v, (ka, (s, x))))
          (overlay_hit t read).symm) fun _ => rfl
    | inr empty =>
        cases empty
        obtain ⟨drawn, drawnEq, drawnSpec⟩ := missCase read
        have step : ∀ v, drawn v = SFinite.bindContext (Hom.constant _ _
            (Laws.embed .prob (space (.arrow .nat result))
              (memValue .nat firstOrder (interpret m.body bodyI) x)))
            (freshKernel (Hom.comp (Laws.embed .sfin (space state)) (interpret (m.next y) nextI))
              (SFinite.unit _) c ka s x) v := by
          intro v
          rw [drawnSpec v, continue_, SFinite.bindContext_apply]
          refine SFinite.bind_congr rfl fun t => ?_
          rw [SFinite.bindContext_apply]
          show _ = freshKernel (Hom.comp (Laws.embed .sfin (space state))
            (interpret (m.next y) nextI)) (SFinite.unit _) c ka s x (v, t)
          rw [freshKernel_apply]
          exact SFinite.bind_congr rfl fun _ => rfl
        rw [drawnEq]
        refine (SFinite.bind_congr rfl step).trans ((lazyRead firstOrder (interpret m.body bodyI)
          x ka.1 _ fun v t other agree => ?_).symm.trans (SFinite.bind_congr rfl fun t => ?_))
        · rw [freshKernel_apply, freshKernel_apply]
          exact SFinite.bind_congr rfl fun point => congrArg
            (fun table => SFinite.unit (environment (state :: .arrow .nat result :: context)) (point, (table, x)))
            (overlay_append_agree c ka.1 v agree)
        · show freshKernel (Hom.comp (Laws.embed .sfin (space state)) (interpret (m.next y) nextI))
              (SFinite.unit _) c ka s x (t ka.1, t) =
            readKernel (Hom.comp (Laws.embed .sfin (space state)) (interpret (m.next y) nextI))
              (SFinite.unit _) s c x (ka, t)
          rw [freshKernel_apply, readKernel_apply]
          exact SFinite.bind_congr (congrArg (fun v => interpret (m.next y) nextI (v, (ka, (s, x))))
            (overlay_miss t read).symm) fun point => congrArg
              (fun table => SFinite.unit (environment (state :: .arrow .nat result :: context)) (point, (table, x)))
              (overlay_append_self c t ka.1)
  · refine (SFinite.bind_unit _).symm.trans ((chainStep_apply _ _ _ _).trans ?_)
    refine m.sourceStep_bind chooseI nextI s (overlay c t) x _ _ fun ka => ?_
    show readKernel (Hom.comp (Laws.embed .sfin (space state)) (interpret (m.next y) nextI))
      (SFinite.unit _) s c x (ka, t) = _
    rw [readKernel_apply]
    exact SFinite.bind_congr rfl fun _ => rfl

/-- The target's steps from a state and cache, then the table drawn after them,
are the table drawn and read through the cache, then the source's steps: the
fusion of the chain's kernels along `targetStep_fusion`. -/
theorem targetRun_law (ys : List input) (ready : m.Ready ys) (s : (space state).Carrier)
    (c : Cache result) (x : (environment context).Carrier) :
    m.targetRun ready m.targetTail (targetTail_interpretable ready) ((s, c), x) =
      SFinite.bind (Laws.embed .prob (space (.arrow .nat result))
          (memValue .nat ready.firstOrder (interpret m.body ready.body) x))
        (Hom.comp (m.sourceRun ready) (sourceAt s c x)) := by
  have observeAt : ∀ point, Hom.comp (Laws.embed .prob (space observed))
      (interpret m.targetTail (targetTail_interpretable ready)) point =
        SFinite.bind (m.relate ready.body ready.firstOrder point)
          (Hom.comp (Laws.embed .prob (space observed)) (interpret (Phrase.ret m.observe) ready.observe)) := by
    rintro ⟨⟨s', c'⟩, x'⟩
    change Cache result at c'
    refine (m.targetTail_apply ready _ s' c' x').trans ?_
    rw [relate_apply]
    exact SFinite.bind_congr rfl fun _ => (Laws.embed_unit .prob _).symm
  have fused := Fold.kernel_fusion (m.relate ready.body ready.firstOrder)
    (fun y : {y : input // y ∈ ys} => chainStep (m.sourceStep y.1)
      (m.sourceStep_interpretable (ready.choose y.1 y.2) (ready.next y.1 y.2)))
    (fun y : {y : input // y ∈ ys} => chainStep (m.targetStep y.1)
      (m.targetStep_interpretable ready.body (ready.choose y.1 y.2) (ready.next y.1 y.2)))
    ys.attach (fun y _ point => m.targetStep_fusion ready.body ready.firstOrder
      (ready.choose y.1 y.2) (ready.next y.1 y.2) point) ((s, c), x)
  refine (chainRun_kernel m.targetStep m.targetTail (targetTail_interpretable ready) ys _ ((s, c), x)).trans ?_
  rw [chainKernel_attach]
  refine (SFinite.bind_congr (right := Hom.comp (SFinite.extend (Hom.comp (Laws.embed .prob (space observed))
    (interpret (Phrase.ret m.observe) ready.observe))) (m.relate ready.body ready.firstOrder)) rfl observeAt).trans ?_
  refine (SFinite.bind_assoc _ _ _).symm.trans ?_
  refine (congrArg (SFinite.bind · _) fused).trans ?_
  refine (SFinite.bind_assoc _ _ _).trans ?_
  rw [relate_apply]
  refine SFinite.bind_congr rfl fun t => ?_
  refine Eq.symm ((chainRun_kernel (grade := .prob) m.sourceStep (Phrase.ret m.observe) ready.observe
    ys _ (sourceAt s c x t)).trans ?_)
  rw [chainKernel_attach]
  rfl

/-- The target, which carries a keyed cache and draws the table after the
chain, has the source's law. -/
@[trust_claim] theorem memChain_law (ys : List input) (ready : m.Ready ys) :
    interpret (m.target ys) (target_interpretable ready) =
      interpret (m.source ys) (source_interpretable ready) := by
  refine Hom.ext fun x => ?_
  have start : ∀ point, m.targetRun ready m.targetTail (targetTail_interpretable ready)
      ((point, []), x) = SFinite.bindContext (Hom.constant _ _
        (Laws.embed .prob (space (.arrow .nat result))
          (memValue .nat ready.firstOrder (interpret m.body ready.body) x)))
        (afterKernel (m.sourceRun ready) [] x) point := by
    intro point
    rw [m.targetRun_law, SFinite.bindContext_apply]
    exact SFinite.bind_congr rfl fun _ => rfl
  refine (chain_embed m.targetStep m.targetTail (targetTail_interpretable ready) ys
    (steps_interpretable ready) m.targetStart (targetStart_interpretable ready) x
    (target_interpretable ready)).trans ?_
  rw [m.targetStart_bind ready x]
  refine (SFinite.bind_congr rfl start).trans ?_
  rw [SFinite.bind_comm]
  refine Eq.trans ?_ (interpret_bind_embed (left := .prob) (right := .sfin) _ _
    (source_interpretable ready) x).symm
  refine SFinite.bind_congr rfl fun t => ?_
  rw [SFinite.bindContext_apply]
  show _ = Laws.embed (Grade.join .sfin .prob) (space observed)
    (interpret (Phrase.bind (left := .sfin) (right := .prob)
      (chainCode m.sourceStep ys (m.start.weaken _)) (Phrase.ret m.observe))
      (source_interpretable ready).2 (t, x))
  rw [chain_embed m.sourceStep (Phrase.ret m.observe) ready.observe ys
    (fun y member => m.sourceStep_interpretable (ready.choose y member) (ready.next y member))
    (m.start.weaken _) (ready.start.rename _) (t, x)]
  exact SFinite.bind_congr (interpret_rename_at m.start ready.start (Renaming.weaken _) _ (t, x) x
    fun _ => rfl).symm fun point => congrArg (fun table => m.sourceRun ready (point, (table, x)))
      (overlay_nil t)

end MemoChain

end RePPL.Ch.HigherOrder
