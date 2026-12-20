module

import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.FirstOrder.MemoCache
public import RePPL.Ch.Surface.Derived.Fold
public import RePPL.Ch.Surface.Derived.Retry
public import RePPL.Ch.Syntax.Binding.PartialRenaming
public import RePPL.Ch.Syntax.Type.Effect
public import RePPL.Ch.Syntax.Walk.PhraseEq
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# A memo table as a store

A memo table can be carried as a store: a list of keys and the values read at
them, in first-access order. A read of the table at a key becomes a lookup in
the store. A hit returns the value held, and a miss draws the body at the key,
appends the entry and returns the value (`readCode`). The store threads
through sequencing, case splits, `lift`, `promote`, folds and state loops,
whose states carry it. The certificate (`Translate.Certificate`) states which
store-passing code translates which source, and `memo_compile` finds one.

The threading is generic in what a translation carries (`Carried`): the
table's key and answer types and the store that stands for it. Only the read
depends on the table. A typed derivation (`Translate.Typed`) takes a reader,
the code emitted for each read, and its soundness (`Typed.fundamental`) takes
a model of the table, its law given a store and the order in which stores
grow, with a proof that each emitted read simulates the source read
(`Typed.Reads`) and that every store's law has mass one. The memo table is one instance (`Typed.Closed.model`,
`Typed.Closed.reader`, `Typed.Closed.reads`).

`Hole` names where the table sits in a source context and how the target
context differs: the table is gone, a recursive call's type carries the store,
and a target may hold variables the source does not, such as the store a
recursion was entered with.

A read written inside a value, as in `score (w (t k))`, is a value that reads
(`TranslatesVal.read`), and a value that holds one binds it first
(`TranslatesVal.bind`, `TranslatesAt.bindValue`).

A promote made total (`Rewrite.total`) translates to a total form
(`TranslatesAt.total`), asking only that the source promote be safe: at mass
one the translation's body has mass one too, so its total form is its body.
-/
namespace RePPL.Ch.Meaning.Memo.Translate

open Syntax.Core Syntax.Type Syntax.Binding Syntax.Binding.PartialRenaming FirstOrder.MemoCache

/-- What a store-passing translation carries for one table: the table's keys
and answers, and the store that stands for it. -/
structure Carried where
  key : Ty
  answer : Ty
  store : Ty

/-- The table that is carried, as the source reads it. -/
abbrev Carried.table (carried : Carried) : Ty := .arrow carried.key carried.answer

/-- A memo table. -/
abbrev Table (key result : Ty) : Ty := .arrow key result

/-- The store that stands for a table. -/
abbrev Store (key result : Ty) : Ty := keyedCacheTy key result

/-- A memo table carried as its store. -/
abbrev Carried.memo (key result : Ty) : Carried := ⟨key, result, Store key result⟩

/-- The masked recursive handle of a probability-graded `rankFix`. -/
abbrev RankAgain (state answer : Ty) : Ty :=
  .arrow state (.thunk .prob (.sum .unit answer))

/-- A masked recursive handle that carries the store. -/
abbrev RankAgainCarried (store state answer : Ty) : Ty :=
  .arrow (.product state store) (.thunk .prob (.sum .unit (.product answer store)))

/-- Where the table sits in a source context, and the target context that
stands for it. -/
inductive Hole (carried : Carried) (base : Ctx) : Ctx → Ctx → Type where
  | here : Hole carried base (carried.table :: base) base
  | there {source target : Ctx} (bound : Ty) (inner : Hole carried base source target) :
      Hole carried base (bound :: source) (bound :: target)
  | reading {source target : Ctx} {bound passed : Ty} (latent : Latent Effect bound)
      (mapped : Latent.passing carried.store latent = passed)
      (inner : Hole carried base source target) :
      Hole carried base (bound :: source) (passed :: target)
  | rankAgain {source target : Ctx} (state answer : Ty) (inner : Hole carried base source target) :
      Hole carried base (RankAgain state answer :: source)
        (RankAgainCarried carried.store state answer :: target)
  | extra {source target : Ctx} (bound : Ty) (inner : Hole carried base source target) :
      Hole carried base source (bound :: target)

namespace Hole

variable {carried : Carried} {base : Ctx}

structure Image (carried : Carried) (target : Ctx) (ty : Ty) where
  passed : Ty
  latent : Latent Effect ty
  mapped : Latent.passing carried.store latent = passed
  targetVar : Var target passed

def Image.tail {target : Ctx} {ty : Ty} (bound : Ty) (image : Image carried target ty) :
    Image carried (bound :: target) ty :=
  ⟨image.passed, image.latent, image.mapped, .tail image.targetVar⟩

def image? : {source target : Ctx} → Hole carried base source target → {ty : Ty} → Var source ty →
    Option (Image carried target ty)
  | _, _, .here, _, .head => none
  | _, _, .here, ty, .tail boundVar =>
      some ⟨ty, Latent.fill .pure ty, Latent.passing_fill_pure _ _, boundVar⟩
  | _, _, .there bound _, _, .head =>
      some ⟨bound, Latent.fill .pure bound, Latent.passing_fill_pure _ _, .head⟩
  | _, _, .there bound inner, _, .tail boundVar => Image.tail bound <$> inner.image? boundVar
  | _, _, .reading (passed := passed) latent mapped _, _, .head =>
      some ⟨passed, latent, mapped, .head⟩
  | _, _, .reading (passed := passed) _ _ inner, _, .tail boundVar =>
      Image.tail passed <$> inner.image? boundVar
  | _, _, .rankAgain _ _ _, _, .head => none
  | _, _, .rankAgain state answer inner, _, .tail boundVar =>
      Image.tail (RankAgainCarried carried.store state answer) <$> inner.image? boundVar
  | _, _, .extra bound inner, _, boundVar => Image.tail bound <$> inner.image? boundVar

/-- Where a masked `rankFix` handle sits in a hole, and its store-carrying
image in the target. -/
inductive RankVar {state answer : Ty} :
    {source target : Ctx} → Hole carried base source target →
    Var source (RankAgain state answer) →
    Var target (RankAgainCarried carried.store state answer) → Prop where
  | here {source target : Ctx} {inner : Hole carried base source target} :
      RankVar (.rankAgain state answer inner) .head .head
  | there {source target : Ctx} {bound : Ty} {inner : Hole carried base source target}
      {sourceVar : Var source (RankAgain state answer)}
      {targetVar : Var target (RankAgainCarried carried.store state answer)} :
      RankVar inner sourceVar targetVar →
      RankVar (.there bound inner) (.tail sourceVar) (.tail targetVar)
  | reading {source target : Ctx} {bound passed : Ty} {latent : Latent Effect bound}
      {mapped : Latent.passing carried.store latent = passed}
      {inner : Hole carried base source target}
      {sourceVar : Var source (RankAgain state answer)}
      {targetVar : Var target (RankAgainCarried carried.store state answer)} :
      RankVar inner sourceVar targetVar →
      RankVar (.reading latent mapped inner) (.tail sourceVar) (.tail targetVar)
  | rankAgain {source target : Ctx} {s a : Ty} {inner : Hole carried base source target}
      {sourceVar : Var source (RankAgain state answer)}
      {targetVar : Var target (RankAgainCarried carried.store state answer)} :
      RankVar inner sourceVar targetVar →
      RankVar (.rankAgain s a inner) (.tail sourceVar) (.tail targetVar)
  | extra {source target : Ctx} {bound : Ty} {inner : Hole carried base source target}
      {sourceVar : Var source (RankAgain state answer)}
      {targetVar : Var target (RankAgainCarried carried.store state answer)} :
      RankVar inner sourceVar targetVar →
      RankVar (.extra bound inner) sourceVar (.tail targetVar)

/-- The context beneath the table, read in the target. -/
def lower : {source target : Ctx} → (hole : Hole carried base source target) → Renaming base target
  | _, _, here => fun boundVar => boundVar
  | _, _, there _ inner => fun boundVar => .tail (inner.lower boundVar)
  | _, _, reading _ _ inner => fun boundVar => .tail (inner.lower boundVar)
  | _, _, rankAgain _ _ inner => fun boundVar => .tail (inner.lower boundVar)
  | _, _, extra _ inner => fun boundVar => .tail (inner.lower boundVar)

/-- A source variable in the target, unless it is the table or a recursive
call, whose types change. -/
def drop : {source target : Ctx} → Hole carried base source target → PartialRenaming source target
  | _, _, here, _, .head => none
  | _, _, here, _, .tail boundVar => some boundVar
  | _, _, there _ _, _, .head => some .head
  | _, _, there _ inner, _, .tail boundVar => Var.tail <$> inner.drop boundVar
  | _, _, reading _ _ _, _, .head => none
  | _, _, reading _ _ inner, _, .tail boundVar => Var.tail <$> inner.drop boundVar
  | _, _, rankAgain _ _ _, _, .head => none
  | _, _, rankAgain _ _ inner, _, .tail boundVar => Var.tail <$> inner.drop boundVar
  | _, _, extra _ inner, _, boundVar => Var.tail <$> inner.drop boundVar

/-- The table's variable in the source. -/
def tableVar : {source target : Ctx} → Hole carried base source target → Var source carried.table
  | _, _, here => .head
  | _, _, there _ inner => .tail inner.tableVar
  | _, _, reading _ _ inner => .tail inner.tableVar
  | _, _, rankAgain _ _ inner => .tail inner.tableVar
  | _, _, extra _ inner => inner.tableVar

/-- Whether a variable is the table. -/
def table? : {source target : Ctx} → Hole carried base source target → {ty : Ty} → Var source ty →
    Option (PLift (ty = carried.table))
  | _, _, here, _, .head => some ⟨rfl⟩
  | _, _, here, _, .tail _ => none
  | _, _, there _ _, _, .head => none
  | _, _, there _ inner, _, .tail boundVar => inner.table? boundVar
  | _, _, reading _ _ _, _, .head => none
  | _, _, reading _ _ inner, _, .tail boundVar => inner.table? boundVar
  | _, _, rankAgain _ _ _, _, .head => none
  | _, _, rankAgain _ _ inner, _, .tail boundVar => inner.table? boundVar
  | _, _, extra _ inner, _, boundVar => inner.table? boundVar

/-- Whether a hole has no reading position: every variable it keeps is kept
as it is, a recursive call, or an extra, so its translation reads the table
only through its reader. -/
def uniform : {source target : Ctx} → Hole carried base source target → Bool
  | _, _, .here => true
  | _, _, .there _ inner => inner.uniform
  | _, _, .reading .. => false
  | _, _, .rankAgain .. => false
  | _, _, .extra _ inner => inner.uniform

end Hole

/-! ### Store code -/

section Store

variable {keyTy result : Ty} (keyed : Key keyTy) {base : Ctx} {target : Ctx}

/-- The body reads the key on a miss, beneath the miss's unit. -/
def drawSubst {source : Ctx} (hole : Hole (Carried.memo keyTy result) base source target) (key : Val target keyTy) :
    Substitution (keyTy :: base) (.unit :: Store keyTy result :: target)
  | _, .head => (key.weaken (Store keyTy result)).weaken .unit
  | _, .tail boundVar => .var (.tail (.tail (hole.lower boundVar)))

/-- The store's entry at the key, if it holds one. -/
def heldCode (key : Val target keyTy) : Val (Store keyTy result :: target) (.sum result .unit) :=
  ch% store ⊢ Keyed.lookupAt keyed key store

/-- A hit: the value held, beside the store. -/
def hitCode : Code (result :: Store keyTy result :: target) .prob (.product result (Store keyTy result)) :=
  ch% store, value ⊢ pure (value, store)

inductive Insertion where
  | append
  | prepend

def extendedCode (key : Val target keyTy) (insertion : Insertion := .append) :
    Val (result :: .unit :: Store keyTy result :: target) (Store keyTy result) :=
  match insertion with
  | .append => ch% store, missing, value ⊢ appendAt store (key, value)
  | .prepend => ch% store, missing, value ⊢ (key, value) :: store

def missCode {source : Ctx} (hole : Hole (Carried.memo keyTy result) base source target)
    (body : Code (keyTy :: base) .prob result) (key : Val target keyTy) (insertion : Insertion := .append) :
    Code (.unit :: Store keyTy result :: target) .prob (.product result (Store keyTy result)) :=
  ch% do
    let value ← body.subst (drawSubst hole key)
    return (value, extendedCode (insertion := insertion) key)

def readCodeWith (body : Code (keyTy :: base) .prob result) (insertion : Insertion)
    {source target : Ctx} (hole : Hole (Carried.memo keyTy result) base source target)
    (key : Val target keyTy) :
    Code (Store keyTy result :: target) .prob (.product result (Store keyTy result)) :=
  ch%
    match heldCode keyed key with
    | inl value => hitCode
    | inr _ => missCode (insertion := insertion) hole body key

/-- Look the key up in the store: the value held and the store on a hit, a
draw of the body and the store with the entry appended on a miss. -/
def readCode {source : Ctx} (hole : Hole (Carried.memo keyTy result) base source target)
    (body : Code (keyTy :: base) .prob result) (key : Val target keyTy) :
    Code (Store keyTy result :: target) .prob (.product result (Store keyTy result)) :=
  readCodeWith keyed body .append hole key

end Store

section Passing

variable {store : Ty} {target : Ctx}

/-- Code that reads no table, keeping the store. -/
def keep {ty : Ty} : {grade : Grade} → Code target grade ty →
    Code (store :: target) grade (.product ty store)
  | .prob, code => ch% cache ⊢ do
    let result ← code
    return (result, cache)
  | .sfin, code => ch% cache ⊢ do
    let result ← code
    lift (pure (result, cache))

/-- After a step, its value and store stand for the next step's binder and
store. -/
def unpair {bound : Ty} :
    Substitution (store :: bound :: target) (.product bound store :: store :: target)
  | _, .head => .projectSecond (.var .head)
  | _, .tail .head => .projectFirst (.var .head)
  | _, .tail (.tail boundVar) => .var (.tail (.tail boundVar))

/-- Run a step, then the next at its value with the store it leaves. -/
def seq {bound ty : Ty} {left right : Grade}
    (first : Code (store :: target) left (.product bound store))
    (next : Code (store :: bound :: target) right (.product ty store)) :
    Code (store :: target) (Grade.join left right) (.product ty store) :=
  ch% do
    let pair ← first
    next.subst unpair

/-- A branch's binder above the store. -/
def swapTop {bound : Ty} : Renaming (store :: bound :: target) (bound :: store :: target)
  | _, .head => .tail .head
  | _, .tail .head => .head
  | _, .tail (.tail boundVar) => .tail (.tail boundVar)

/-- A fold's step reads its element, and its state and store from the pair the
fold carries. -/
def foldSubst {element state : Ty} :
    Substitution (store :: element :: state :: target)
      (element :: .product state store :: store :: target)
  | _, .head => .projectSecond (.var (.tail .head))
  | _, .tail .head => .var .head
  | _, .tail (.tail .head) => .projectFirst (.var (.tail .head))
  | _, .tail (.tail (.tail boundVar)) => .var (.tail (.tail (.tail boundVar)))

/-- A step's outcome beside its store, as a left state or a right answer each
paired with the store. -/
def distribute {context : Ctx} {state answer : Ty} :
    Code (.product (.sum state answer) store :: context) .prob
      (.sum (.product state store) (.product answer store)) :=
  ch% step ⊢
    match step.1 with
    | inl state => pure (inl (state, step.2))
    | inr answer => pure (inr (answer, step.2))

/-- A translated state loop step over the carried pair. -/
def outcome {state answer : Ty} : {grade : Grade} →
    Code (store :: state :: target) grade (.product (.sum state answer) store) →
    Code (.product state store :: store :: target) grade
      (.sum (.product state store) (.product answer store))
  | .prob, step => ch% do
    let result ← step.subst unpair
    distribute
  | .sfin, step => ch% do
    let result ← step.subst unpair
    lift distribute

/-- Project the state component out of a carried `(state, store)` pair. -/
def stateOnly {state store : Ty} : Substitution [state] [.product state store]
  | _, .head => .projectFirst (.var .head)

/-- A closed rank over states lifted to `(state, store)` pairs by projecting the
state. -/
def rankPair {state store rankTy : Ty} (rank : Val [state] rankTy) :
    Val [.product state store] rankTy :=
  rank.subst stateOnly

/-- Place a translated `rankFix` body over its carried `(state, store)` pair and
masked handle, skipping the outer initial store. -/
def rankUnpair {againTy state : Ty} :
    Substitution (store :: state :: againTy :: target)
      (.product state store :: againTy :: store :: target)
  | _, .head => .projectSecond (.var .head)
  | _, .tail .head => .projectFirst (.var .head)
  | _, .tail (.tail .head) => .var (.tail .head)
  | _, .tail (.tail (.tail boundVar)) => .var (.tail (.tail (.tail boundVar)))

def maskedReply {answer : Ty} (cache : Val target store)
    (request : Val target (.thunk .prob (.sum .unit (.product answer store)))) :
    Code target .prob (.product (.sum .unit answer) store) :=
  ch% do
    let outcome ← force request
    match outcome with
    | inl _ => pure (inl (), cache)
    | inr answered => pure (inr answered.1, answered.2)

def maskedReader {state answer : Ty} (again : Val target (RankAgainCarried store state answer)) :
    Val target (.arrow (.product state store) (.thunk .prob (.product (.sum .unit answer) store))) :=
  ch% fun request => thunk (maskedReply request.2 (again request))

/-- Call a store-carrying `rankFix` handle at an argument and the current store:
a masked call returns `(Sum.inl (), store)`, and an answered call unpacks
`(Sum.inr value, store')`. -/
def callRankAgain {state answer : Ty}
    (targetAgain : Var target (RankAgainCarried store state answer))
    (argument : Val target state) :
    Code (store :: target) .prob (.product (.sum .unit answer) store) :=
  let again : Val target (RankAgainCarried store state answer) := .var targetAgain
  ch% cache ⊢ maskedReply cache (again (argument, cache))

/-- The curried store-passing reading of a masked `rankFix` handle, used by the
relational environment invariant of `Hole.rankAgain`. -/
def curriedRankAgain {state answer : Ty} :
    Val [RankAgainCarried store state answer]
      (.arrow state (.arrow store (.thunk .prob (.product (.sum .unit answer) store)))) :=
  ch% again ⊢ fun argument cache => thunk (maskedReply cache (again (argument, cache)))

/-- The latent effect assignment of a `rankFix` handle: pure argument, reading
probability thunk over a pure `unit ⊕ answer`. -/
def rankAgainLatent (state answer : Ty) : Latent Effect (RankAgain state answer) :=
  (.pure, Latent.fill .pure state, (.reads, Latent.fill .pure (.sum .unit answer)))

theorem rankAgainPassing (store state answer : Ty) :
    Latent.passing store (rankAgainLatent state answer) =
      .arrow state (.arrow store (.thunk .prob (.product (.sum .unit answer) store))) := by
  show Ty.arrow (Latent.passing store (Latent.fill .pure state))
      (Ty.arrow store (.thunk .prob (.product (Latent.passing store (Latent.fill .pure (.sum .unit answer))) store))) = _
  rw [Latent.passing_fill_pure, Latent.passing_fill_pure]

def projectFrom {ty : Ty} {grade : Grade} (initial : Val target store)
    (code : Code (store :: target) grade (.product ty store)) : Code target grade ty :=
  let result : Code (.product ty store :: store :: target) grade ty :=
    Surface.Derived.Fold.unit (ch% pair ⊢ pair.1)
  ch% do
    let cache := initial
    Surface.Derived.Fold.seq code result

/-- Start from the empty store and keep the result. -/
def project {element ty : Ty} : {grade : Grade} →
    Code (.list element :: target) grade (.product ty (.list element)) → Code target grade ty :=
  fun {_} code => projectFrom .listNil code

end Passing

section Read

variable {carried : Carried} {base : Ctx}

/-- The read of the table at a key, in the source. -/
def readAt {source target : Ctx} (hole : Hole carried base source target) (key : Val source carried.key) :
    Val source carried.answer :=
  .app (.var hole.tableVar) key

end Read

end RePPL.Ch.Meaning.Memo.Translate
