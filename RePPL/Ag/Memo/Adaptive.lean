import RePPL.Ag.Memo.Reads
import Trust.Claim

/-! # Reading a memo table at keys that earlier reads return

`memAdaptive` rewrites `t ← mem κ body; K` when `K` reads `t` in a chain of
let-position reads, `x₁ := t k₁; …; xₙ := t kₙ; rest`, where each key `kⱼ` may
mention the earlier reads `x₁ … xⱼ₋₁` and the enclosing context, and `rest`
does not mention `t`. Each read becomes a case on whether its key is cached,
then a bind: `xⱼ ← case (first i < j with kᵢ == kⱼ) of inl v => ret v |
inr () => body[kⱼ]`. A repeated key reads its cached value, and a new key draws
the body once.

`memAdaptive_sound` proves the rewrite has the source's kernel. The proof
walks the chain with a cache. The source reads the table through the cache's
overlay, and a miss draws its key afresh: a quantity of the table and its value
at a key, which ignores the table's own value there, integrates as a draw from
the key's law followed by the table (`Pi.IsProduct.lintegral_read`).
-/

set_option autoImplicit false

namespace RePPL.Ag.Memo

open RePPL.Ch RePPL.Ch.Semantics
open Problib.Measure Problib.Real

variable {outer : Ctx} {key result : Ty} {grade : Grade} {ty : Ty}

/-! ### The table beneath the reads -/

/-- Strengthen past the table, which sits beneath the reads made so far. -/
def dropTable : (depth : Nat) →
    Finite.PartialRenaming (Sites depth result (Ty.arrow key result :: outer)) (Sites depth result outer)
  | 0 => rootKeys
  | depth + 1 =>
      Finite.PartialRenaming.lift (dropTable depth)

/-- Put the table back beneath the reads. -/
def insertTable : (depth : Nat) →
    Renaming (Sites depth result outer) (Sites depth result (Ty.arrow key result :: outer))
  | 0 => Renaming.weaken _
  | depth + 1 => Renaming.lift (insertTable depth)

theorem insertTable_dropTable : (depth : Nat) → ∀ {ty : Ty}
    (boundVar : Var (Sites depth result (Ty.arrow key result :: outer)) ty)
    (image : Var (Sites depth result outer) ty),
    dropTable depth boundVar = some image → insertTable depth image = boundVar
  | 0, _, .head, _, found => by cases found
  | 0, _, .tail _, _, found => by cases found; rfl
  | _ + 1, _, .head, _, found => by cases found; rfl
  | depth + 1, _, .tail boundVar, image, found => by
      change Var.tail <$> dropTable depth boundVar = some image at found
      revert found
      cases below : dropTable (key := key) (result := result) (outer := outer) depth boundVar with
      | none => intro found; cases found
      | some inner =>
          intro found
          cases found
          exact congrArg Var.tail (insertTable_dropTable depth boundVar inner below)

/-- An environment with the table put back beneath the reads. -/
def insertEnv : (depth : Nat) → Env base (Sites depth result outer) →
    (Ty.arrow key result).denote base → Env base (Sites depth result (Ty.arrow key result :: outer))
  | 0, environment, table => (table, environment)
  | depth + 1, environment, table => (environment.1, insertEnv depth environment.2 table)

/-- The enclosing environment beneath the reads. -/
def outerEnv : (depth : Nat) → Env base (Sites depth result outer) → Env base outer
  | 0, environment => environment
  | depth + 1, environment => outerEnv depth environment.2

theorem insertTable_eval : (depth : Nat) → (environment : Env base (Sites depth result outer)) →
    (table : (Ty.arrow key result).denote base) →
    Renaming.eval base (insertTable (key := key) depth) (insertEnv depth environment table) = environment
  | 0, environment, table => Renaming.eval_weaken base table environment
  | depth + 1, environment, table => by
      change Renaming.eval base (Renaming.lift (insertTable depth))
        (environment.1, insertEnv depth environment.2 table) = environment
      rw [Renaming.eval_lift, insertTable_eval depth]
      rfl

theorem table_get : (depth : Nat) → (environment : Env base (Sites depth result outer)) →
    (table : (Ty.arrow key result).denote base) →
    (outerVar depth (.head : Var (Ty.arrow key result :: outer) _)).get base
      (insertEnv depth environment table) = table
  | 0, _, _ => rfl
  | depth + 1, environment, table => table_get depth environment.2 table

theorem outerVar_get {ty : Ty} : (depth : Nat) → (boundVar : Var outer ty) →
    (environment : Env base (Sites depth result outer)) →
    (outerVar depth boundVar).get base environment = boundVar.get base (outerEnv depth environment)
  | 0, _, _ => rfl
  | depth + 1, boundVar, environment => outerVar_get depth boundVar environment.2

/-! ### Chains of reads -/

/-- A chain of let-position reads: each read's key, over the reads before it
and the enclosing context, then the code after the chain. -/
inductive Chain (outer : Ctx) (key result : Ty) (grade : Grade) (ty : Ty) : Nat → Type where
  | done {depth : Nat} (rest : Code (Sites depth result outer) grade ty) :
      Chain outer key result grade ty depth
  | read {depth : Nat} (keyValue : Val (Sites depth result outer) key) (keyPure : Pure keyValue)
      (next : Chain outer key result grade ty (depth + 1)) : Chain outer key result grade ty depth

/-- The continuation a chain reads: each read of the table in let position,
then the code after the chain beneath the table. -/
def Chain.source : {depth : Nat} → Chain outer key result grade ty depth →
    Code (Sites depth result (Ty.arrow key result :: outer)) grade ty
  | depth, .done rest => rest.rename (insertTable depth)
  | depth, .read keyValue _ next =>
      .bind (.ret (.app (.var (outerVar depth .head)) (keyValue.rename (insertTable depth))))
        next.source

/-- Whether the builder reconstructs every key and the code after the chain. -/
noncomputable def Chain.buildable : {depth : Nat} → Chain outer key result grade ty depth → Bool
  | _, .done rest => Semantics.buildable rest
  | _, .read keyValue _ next => Semantics.buildable keyValue && next.buildable

/-- The longest chain `memAdaptive` takes. -/
def adaptiveLimit : Nat := 16

/-- The chain of the code after the reads: the table must not occur in it. -/
def chainDone? {depth : Nat} (code : Code (Sites depth result (Ty.arrow key result :: outer)) grade ty) :
    Except String {found : Chain outer key result grade ty depth // found.source = code} :=
  match strengthened : Finite.renameOption code (dropTable depth) with
  | some rest => .ok ⟨.done rest, Finite.rename_of_renameOption code (dropTable depth)
      (insertTable depth) (insertTable_dropTable depth) strengthened⟩
  | none => .error "memAdaptive: the table is used other than by a let-bound read; bind \
      each read as `let x := t k`, inner reads first, before the code that uses `x`"

/-- Recognize a chain of reads, refusing in one line what it does not take. -/
def chain? : (remaining : Nat) → {depth : Nat} → {grade : Grade} → {ty : Ty} →
    (code : Code (Sites depth result (Ty.arrow key result :: outer)) grade ty) →
    Except String {found : Chain outer key result grade ty depth // found.source = code}
  | remaining, depth, _, _,
      .bind (.ret (.app (argument := argument) (result := value) (.var table) keyArg)) rest =>
      if argumentSame : argument = key then
      if valueSame : value = result then
        match argument, value, argumentSame, valueSame, table, keyArg, rest with
        | _, _, rfl, rfl, table, keyArg, rest =>
            if same : table = outerVar depth .head then
              match remaining with
              | 0 => .error s!"memAdaptive: the chain has more than {adaptiveLimit} reads; each \
                  read compares its key with every earlier one"
              | remaining + 1 =>
                  match strengthened : Finite.renameOption keyArg (dropTable depth) with
                  | none => .error "memAdaptive: a key reads the table; write the inner read as \
                      `let a := t k` before the read that uses `a`"
                  | some keyValue =>
                      if keyPure : keyValue.admitted = true then
                        (chain? remaining (depth := depth + 1) rest).map fun next =>
                          ⟨.read keyValue keyPure next.1, by
                            subst same
                            change Phrase.bind (.ret (.app (.var (outerVar depth .head))
                              (keyValue.rename (insertTable depth)))) next.1.source = _
                            rw [next.2, Finite.rename_of_renameOption keyArg (dropTable depth)
                              (insertTable depth) (insertTable_dropTable depth) strengthened]⟩
                      else .error "memAdaptive: a key is not a pure value"
            else chainDone? (.bind (.ret (.app (.var table) keyArg)) rest)
      else chainDone? (.bind (.ret (.app (.var table) keyArg)) rest)
      else chainDone? (.bind (.ret (.app (.var table) keyArg)) rest)
  | _, _, _, _, code => chainDone? code
termination_by structural remaining _ _ _ _ => remaining

/-! ### The cache -/

/-- A key read earlier, with the variable that holds its value. -/
structure Cached (context : Ctx) (key result : Ty) where
  keyValue : Val context key
  value : Val context result
  keyPure : Pure keyValue
  valuePure : Pure value

/-- An entry beneath one more binder. -/
def Cached.weaken {context : Ctx} {bound : Ty} (entry : Cached context key result) :
    Cached (bound :: context) key result where
  keyValue := entry.keyValue.weaken bound
  value := entry.value.weaken bound
  keyPure := (entry.keyValue.admitted_rename (Renaming.weaken bound)).trans entry.keyPure
  valuePure := (entry.value.admitted_rename (Renaming.weaken bound)).trans entry.valuePure

/-- Whether an entry has a key, and its value if so. -/
def cacheArm (keyType : Key key) (comparable : Comparable keyType = true)
    (resultTotal : result.total = true) {context : Ctx} (keyValue : Val context key)
    (keyPure : Pure keyValue) (entry : Cached context key result) :
    Arm context (.sum result .unit) where
  condition := keyEq keyType comparable keyValue entry.keyValue
  value := .inl entry.value
  conditionPure := keyEq_pure keyType comparable keyPure entry.keyPure
  valuePure := by
    simp only [Ch.Pure, Phrase.admitted, resultTotal, Ty.total, entry.valuePure, Bool.and_self]

/-- The value of the first cached entry with a key, or `inr ()` when none has it. -/
abbrev cacheLookup (keyType : Key key) (comparable : Comparable keyType = true)
    (resultTotal : result.total = true) {context : Ctx} (keyValue : Val context key)
    (keyPure : Pure keyValue) (cache : List (Cached context key result)) :
    Val context (.sum result .unit) :=
  firstMatch (cache.map (cacheArm keyType comparable resultTotal keyValue keyPure)) (.inr .unit)

theorem missPure (resultTotal : result.total = true) {context : Ctx} :
    Pure (Phrase.inr (left := result) .unit : Val context (.sum result .unit)) := by
  simp only [Ch.Pure, Phrase.admitted, resultTotal, Ty.total, Bool.and_self]

/-- The body's parameter at a key over the reads, beneath the case's binder. -/
def keySubst (depth : Nat) (keyValue : Val (Sites depth result outer) key) :
    Substitution (key :: outer) (.unit :: Sites depth result outer)
  | _, .head => keyValue.weaken .unit
  | _, .tail boundVar => .var (.tail (outerVar depth boundVar))

/-- A read: the cached value if its key is cached, else one draw of the body
at its key. -/
def lookupCode (keyType : Key key) (comparable : Comparable keyType = true)
    (resultTotal : result.total = true) (body : Code (key :: outer) .prob result) (depth : Nat)
    (keyValue : Val (Sites depth result outer) key) (keyPure : Pure keyValue)
    (cache : List (Cached (Sites depth result outer) key result)) :
    Code (Sites depth result outer) .prob result :=
  .sumCases (cacheLookup keyType comparable resultTotal keyValue keyPure cache) (.ret (.var .head))
    (body.subst (keySubst depth keyValue))

/-- The newest read, as a cache entry beneath its own binder. -/
def newEntry {depth : Nat} (resultTotal : result.total = true)
    (keyValue : Val (Sites depth result outer) key) (keyPure : Pure keyValue) :
    Cached (Sites (depth + 1) result outer) key result where
  keyValue := keyValue.weaken result
  value := .var .head
  keyPure := (keyValue.admitted_rename (Renaming.weaken result)).trans keyPure
  valuePure := resultTotal

/-- The rewritten chain: each read a lookup, then a bind. -/
def Chain.program (keyType : Key key) (comparable : Comparable keyType = true)
    (resultTotal : result.total = true) (body : Code (key :: outer) .prob result) :
    {depth : Nat} → Chain outer key result grade ty depth →
      List (Cached (Sites depth result outer) key result) → Code (Sites depth result outer) grade ty
  | _, .done rest, _ => rest
  | depth, .read keyValue keyPure next, cache =>
      .bind (lookupCode keyType comparable resultTotal body depth keyValue keyPure cache)
        (next.program keyType comparable resultTotal body
          (newEntry resultTotal keyValue keyPure :: cache.map Cached.weaken))

/-- Rewrite a memo allocation whose continuation reads the table in a chain of
let-position reads, each key over the reads before it and the enclosing
context. Each read becomes a case on whether its key is cached, then a bind.

The cached test compares keys with `keyEq`: `natEq` at naturals, `indexEq` at
indices, a Boolean case at Booleans, and componentwise at the unit and pairs of
these. Other key types refuse by name. The chain holds at most
`adaptiveLimit` reads. Read `j` compares its key with the `j - 1` keys before
it, so a chain of `n` reads has `n (n - 1) / 2` comparisons, and the rewrite's
size grows quadratically in `n` beyond the keys and the body copies, one copy
per read. -/
def memAdaptive : {grade : Grade} → {ty : Ty} → Code outer grade ty → Except String (Code outer grade ty)
  | _, _, .bind (.mem (key := memoKey) (result := value) keyType body) continuation =>
      if comparable : Comparable keyType = true then
        if resultTotal : value.total = true then
          (chain? adaptiveLimit (depth := 0) continuation).map fun found =>
            found.1.program keyType comparable resultTotal body []
        else .error s!"memAdaptive: the table's result type {repr value} is not total"
      else .error s!"memAdaptive: keys of type {repr memoKey} have no equality; the cached \
        test compares naturals, indices, Booleans, the unit, and pairs of these"
  | _, _, _ => .error "memAdaptive: the program is not `t ← mem κ body; …`"

/-! ### Interpretations of the chain -/

section Interpretations

variable {environment : FirstOrderContext outer} {resultType : FirstOrder ty}
  (keyType : Key key) (valueType : FirstOrder result)

/-- A buildable value's measurability. -/
theorem buildable_measurable {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    (resultType : FirstOrder ty) (value : Val context ty) (pure : Pure value)
    (built : Semantics.buildable value = true) : ValueMeasurable environment resultType value pure :=
  ((ValueEvidence.build? environment resultType value).reconstruct
    (buildablePremise value built environment resultType)).measurable

/-- The source chain, read at an environment that holds the table. -/
noncomputable def Chain.sourceMeaning :
    {depth : Nat} → (found : Chain outer key result grade ty depth) → found.buildable = true →
      Interpretation (Sites.context valueType
        (FirstOrderContext.cons (.memo keyType valueType) environment) depth) resultType found.source
  | depth, .done rest, built =>
      (Interpretation.ofBuildable (Sites.context valueType environment depth) resultType rest
        built).rename _ (insertTable depth)
  | depth, .read keyValue keyPure next, built =>
      have tableMeasurable : ValueMeasurable (Sites.context valueType
          (FirstOrderContext.cons (.memo keyType valueType) environment) depth)
          (.memo keyType valueType) (.var (outerVar depth .head)) _ :=
        ValueMeasurable.var _ (outerVar depth .head)
      have keyMeasurable : ValueMeasurable (Sites.context valueType environment depth)
          keyType.countable.firstOrder keyValue keyPure :=
        buildable_measurable keyType.countable.firstOrder keyValue keyPure
          (Bool.and_eq_true_iff.mp built).1
      (Interpretation.ret (result := valueType) _ (ValueMeasurable.memo_app (resultType := valueType)
        keyType tableMeasurable (ValueMeasurable.rename keyMeasurable _ (insertTable depth)))).bind
        (next.sourceMeaning (Bool.and_eq_true_iff.mp built).2)

/-- Every cache entry is measurable. -/
def CacheMeasurable {depth : Nat} (cache : List (Cached (Sites depth result outer) key result)) :
    Prop :=
  ∀ entry ∈ cache,
    ValueMeasurable (Sites.context valueType environment depth) keyType.countable.firstOrder
      entry.keyValue entry.keyPure ∧
    ValueMeasurable (Sites.context valueType environment depth) valueType entry.value
      entry.valuePure

theorem keySubst_measurable {depth : Nat} (keyValue : Val (Sites depth result outer) key)
    (keyPure : Pure keyValue)
    (keyMeasurable : ValueMeasurable (Sites.context valueType environment depth)
      keyType.countable.firstOrder keyValue keyPure) :
    MeasurableSubstitution (FirstOrderContext.cons keyType.countable.firstOrder environment)
      (FirstOrderContext.cons .unit (Sites.context valueType environment depth))
      (keySubst depth keyValue) where
  pure := fun boundVar => by
    cases boundVar with
    | head => exact (keyValue.admitted_rename (Renaming.weaken _)).trans keyPure
    | tail boundVar => exact (environment.lookup boundVar).total
  measurable := fun boundVar => by
    cases boundVar with
    | head => exact ValueMeasurable.rename keyMeasurable _ (Renaming.weaken _)
    | tail boundVar =>
        exact ValueMeasurable.var (FirstOrderContext.cons .unit
          (Sites.context valueType environment depth)) (.tail (outerVar depth boundVar))

theorem cacheLookup_measurable (comparable : Comparable keyType = true) {depth : Nat}
    (keyValue : Val (Sites depth result outer) key) (keyPure : Pure keyValue)
    (keyMeasurable : ValueMeasurable (Sites.context valueType environment depth)
      keyType.countable.firstOrder keyValue keyPure)
    (cache : List (Cached (Sites depth result outer) key result))
    (cacheMeasurable : CacheMeasurable (environment := environment) keyType valueType cache) :
    ValueMeasurable (Sites.context valueType environment depth) (.sum valueType .unit)
      (cacheLookup keyType comparable valueType.total keyValue keyPure cache)
      (firstMatch_pure (missPure valueType.total) _) := by
  unfold cacheLookup
  exact firstMatch_measurable (defaultPure := missPure valueType.total)
    (ValueMeasurable.inr valueType (pure := by first | rfl | simp [Ch.Pure, Phrase.admitted])
      (ValueMeasurable.unit _)) _ fun arm member => by
      obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp member
      exact ⟨keyEq_measurable keyType comparable keyMeasurable (cacheMeasurable entry entryMember).1,
        ValueMeasurable.inl .unit (cacheMeasurable entry entryMember).2⟩

theorem extended_measurable {depth : Nat} (keyValue : Val (Sites depth result outer) key)
    (keyPure : Pure keyValue)
    (keyMeasurable : ValueMeasurable (Sites.context valueType environment depth)
      keyType.countable.firstOrder keyValue keyPure)
    (cache : List (Cached (Sites depth result outer) key result))
    (cacheMeasurable : CacheMeasurable (environment := environment) keyType valueType cache) :
    CacheMeasurable (environment := environment) keyType valueType (depth := depth + 1)
      (newEntry valueType.total keyValue keyPure :: cache.map Cached.weaken) := by
  intro entry member
  cases member with
  | head =>
      exact ⟨ValueMeasurable.rename keyMeasurable _ (Renaming.weaken _),
        ValueMeasurable.var (FirstOrderContext.cons valueType
          (Sites.context valueType environment depth)) .head⟩
  | tail _ member =>
      obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
      exact ⟨ValueMeasurable.rename (cacheMeasurable original originalMember).1 _ (Renaming.weaken _),
        ValueMeasurable.rename (cacheMeasurable original originalMember).2 _ (Renaming.weaken _)⟩

/-- The rewritten chain, from the body's interpretation. -/
noncomputable def Chain.programMeaning (comparable : Comparable keyType = true)
    {body : Code (key :: outer) .prob result}
    (bodyInterpretation : Interpretation
      (FirstOrderContext.cons keyType.countable.firstOrder environment) valueType body) :
    {depth : Nat} → (found : Chain outer key result grade ty depth) → found.buildable = true →
      (cache : List (Cached (Sites depth result outer) key result)) →
      CacheMeasurable (environment := environment) keyType valueType cache →
      Interpretation (Sites.context valueType environment depth) resultType
        (found.program keyType comparable valueType.total body cache)
  | depth, .done rest, built, _, _ =>
      Interpretation.ofBuildable (Sites.context valueType environment depth) resultType rest built
  | depth, .read keyValue keyPure next, built, cache, cacheMeasurable =>
      have keyMeasurable : ValueMeasurable (Sites.context valueType environment depth)
          keyType.countable.firstOrder keyValue keyPure :=
        buildable_measurable keyType.countable.firstOrder keyValue keyPure
          (Bool.and_eq_true_iff.mp built).1
      (Interpretation.sumCases valueType .unit _
        (cacheLookup_measurable keyType valueType comparable keyValue keyPure keyMeasurable cache
          cacheMeasurable)
        (Interpretation.ret _ (ValueMeasurable.var (FirstOrderContext.cons valueType
          (Sites.context valueType environment depth)) .head))
        (bodyInterpretation.subst _ _ (keySubst_measurable (environment := environment) keyType valueType keyValue keyPure
          keyMeasurable))).bind
        (next.programMeaning comparable bodyInterpretation (Bool.and_eq_true_iff.mp built).2 _
          (extended_measurable keyType valueType keyValue keyPure keyMeasurable cache
            cacheMeasurable))

end Interpretations

/-! ### The cache's overlay -/

section Overlay

open Classical in
/-- A table read through cached entries: the newest entry with a key wins. -/
noncomputable def overlay {κ α : Type} : List (κ × α) → (κ → α) → κ → α
  | [], table => table
  | (cachedKey, value) :: rest, table => Pi.replace (overlay rest table) cachedKey value

open Classical in
/-- The value of the newest entry with a key, if any. -/
noncomputable def cachedAt {κ α : Type} (entries : List (κ × α)) (lookupKey : κ) : Option α :=
  (entries.find? fun entry => decide (lookupKey = entry.1)).map Prod.snd

@[trust_claim] theorem overlay_apply {κ α : Type} (table : κ → α) (lookupKey : κ) :
    (entries : List (κ × α)) → overlay entries table lookupKey =
      (cachedAt entries lookupKey).getD (table lookupKey)
  | [] => rfl
  | (cachedKey, value) :: rest => by
      by_cases same : lookupKey = cachedKey
      · subst same
        simp [overlay, cachedAt, Pi.replace_same]
      · rw [overlay, Pi.replace_other _ _ same, overlay_apply table lookupKey rest]
        simp [cachedAt, same]

theorem replace_self {κ α : Type} (table : κ → α) (cachedKey : κ) :
    Pi.replace table cachedKey (table cachedKey) = table := by
  funext other
  by_cases same : other = cachedKey
  · subst same
    exact Pi.replace_same _ _ _
  · exact Pi.replace_other _ _ same

@[trust_claim] theorem overlay_replace {κ α : Type} (entries : List (κ × α)) (table : κ → α) (cachedKey : κ)
    (value : α) :
    Pi.replace (overlay entries (Pi.replace table cachedKey value)) cachedKey value =
      Pi.replace (overlay entries table) cachedKey value := by
  funext other
  by_cases same : other = cachedKey
  · subst same
    rw [Pi.replace_same, Pi.replace_same]
  · rw [Pi.replace_other _ _ same, Pi.replace_other _ _ same, overlay_apply, overlay_apply,
      Pi.replace_other _ _ same]

theorem overlay_measurable {κ α : Type} {space : Space α} :
    (entries : List (κ × α)) →
      MeasurableMap (Space.pi fun _ : κ => space) (Space.pi fun _ : κ => space) (overlay entries)
  | [] => MeasurableMap.identity _
  | (cachedKey, value) :: rest =>
      MeasurableMap.comp (Pi.replace_measurable cachedKey)
        (Space.pair_measurable (overlay_measurable rest) (MeasurableMap.constant _ _ value))

end Overlay

/-! ### Soundness -/

/-- The cache's entries evaluated at an environment. -/
noncomputable def cacheValues {context : Ctx} (cache : List (Cached context key result))
    (environment : Env base context) : List (key.denote base × result.denote base) :=
  cache.map fun entry =>
    (entry.keyValue.eval base entry.keyPure environment, entry.value.eval base entry.valuePure environment)

theorem cacheValues_weaken {context : Ctx} {bound : Ty} (cache : List (Cached context key result))
    (boundValue : bound.denote base) (environment : Env base context) :
    cacheValues (cache.map (Cached.weaken (bound := bound))) (boundValue, environment) =
      cacheValues cache environment := by
  simp only [cacheValues, List.map_map]
  congr 1
  funext entry
  exact Prod.ext (weaken_eval entry.keyValue entry.keyPure _ boundValue environment)
    (weaken_eval entry.value entry.valuePure _ boundValue environment)

open Classical in
@[trust_claim] theorem cacheLookup_eval (keyType : Key key) (comparable : Comparable keyType = true)
    (resultTotal : result.total = true) {context : Ctx} (keyValue : Val context key)
    (keyPure : Pure keyValue) (environment : Env base context) :
    (cache : List (Cached context key result)) →
    (pure : Pure (cacheLookup keyType comparable resultTotal keyValue keyPure cache)) →
    (cacheLookup keyType comparable resultTotal keyValue keyPure cache).eval base pure environment =
      ((cachedAt (cacheValues cache environment) (keyValue.eval base keyPure environment)).map
        Sum.inl).getD (Sum.inr ())
  | [], _ => rfl
  | entry :: rest, pure => by
      have same := keyEq_eval keyType comparable keyValue entry.keyValue keyPure entry.keyPure
        (keyEq_pure keyType comparable keyPure entry.keyPure) environment
      change (Phrase.ite (keyEq keyType comparable keyValue entry.keyValue) (.inl entry.value)
        (cacheLookup keyType comparable resultTotal keyValue keyPure rest)).eval base pure
          environment = _
      simp only [Phrase.eval]
      cases equal : (keyEq keyType comparable keyValue entry.keyValue).eval base
          (keyEq_pure keyType comparable keyPure entry.keyPure) environment with
      | true =>
          have keysEqual := same.mp equal
          simp [cachedAt, cacheValues, keysEqual]
      | false =>
          have keysDiffer : keyValue.eval base keyPure environment ≠
              entry.keyValue.eval base entry.keyPure environment := fun keysEqual =>
            Bool.false_ne_true (equal.symm.trans (same.mpr keysEqual))
          rw [cacheLookup_eval keyType comparable resultTotal keyValue keyPure environment rest]
          simp [cachedAt, cacheValues, keysDiffer]

theorem read_eval {depth : Nat} (keyValue : Val (Sites depth result outer) key)
    (keyPure : Pure keyValue)
    (pure : Pure (Phrase.app (.var (outerVar depth (.head : Var (Ty.arrow key result :: outer) _)))
      (keyValue.rename (insertTable depth))))
    (environment : Env base (Sites depth result outer)) (table : (Ty.arrow key result).denote base) :
    (Phrase.app (.var (outerVar depth .head)) (keyValue.rename (insertTable depth))).eval base pure
        (insertEnv depth environment table) =
      table (keyValue.eval base keyPure environment) := by
  simp only [Phrase.eval]
  rw [Phrase.eval_rename]
  change (outerVar depth .head).get base (insertEnv depth environment table)
      (keyValue.eval base _ (Renaming.eval base (insertTable (key := key) depth) (insertEnv depth environment table))) = _
  rw [table_get, insertTable_eval]

theorem keySubst_eval {depth : Nat} (keyValue : Val (Sites depth result outer) key)
    (keyPure : Pure keyValue)
    (pure : ∀ {ty : Ty} (boundVar : Var (key :: outer) ty), Pure (keySubst depth keyValue boundVar))
    (environment : Env base (Sites depth result outer)) :
    Substitution.eval base (keySubst depth keyValue) pure ((), environment) =
      (keyValue.eval base keyPure environment, outerEnv depth environment) := by
  apply Env.ext
  intro ty boundVar
  simp only [Substitution.eval, Var.get_tabulate]
  cases boundVar with
  | head => exact weaken_eval (bound := Ty.unit) keyValue keyPure _ () environment
  | tail boundVar =>
      change (outerVar depth boundVar).get base environment = _
      rw [outerVar_get]
      rfl

theorem insertEnv_measurable (environment : FirstOrderContext outer) (keyType : Key key)
    (valueType : FirstOrder result) :
    (depth : Nat) → (values : Env base (Sites depth result outer)) →
      MeasurableMap (FirstOrder.memo keyType valueType).space
        (Sites.context valueType (FirstOrderContext.cons (.memo keyType valueType) environment)
          depth).space
        (insertEnv depth values)
  | 0, values => Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ values)
  | depth + 1, values =>
      Space.pair_measurable (MeasurableMap.constant _ _ values.1)
        (insertEnv_measurable environment keyType valueType depth values.2)

/-- The chain read through the cache's overlay, integrated against the table,
is the rewritten chain. -/
@[trust_claim] theorem chain_sound {environment : FirstOrderContext outer} {resultType : FirstOrder ty}
    (keyType : Key key) (valueType : FirstOrder result) (comparable : Comparable keyType = true)
    {body : Code (key :: outer) .prob result}
    (bodyInterpretation : Interpretation
      (FirstOrderContext.cons keyType.countable.firstOrder environment) valueType body) :
    {depth : Nat} → (found : Chain outer key result grade ty depth) →
      (built : found.buildable = true) →
      (cache : List (Cached (Sites depth result outer) key result)) →
      (cacheMeasurable : CacheMeasurable (environment := environment) keyType valueType cache) →
      (values : Env base (Sites depth result outer)) → {set : Set (ty.denote base)} →
      resultType.space.Measurable set →
      lintegral ((bodyInterpretation.mem keyType (environment := environment)).meaning.kernel
          (outerEnv depth values))
          (fun table => (found.sourceMeaning (environment := environment) (resultType := resultType) keyType valueType built).meaning.kernel
            (insertEnv depth values (overlay (cacheValues cache values) table)) set) =
        (found.programMeaning (environment := environment) (resultType := resultType) keyType valueType comparable
          bodyInterpretation built cache cacheMeasurable).meaning.kernel values set
  | depth, .done rest, built, cache, _, values, set, _ => by
      have probability := (bodyInterpretation.mem keyType (environment := environment)).meaning.probability
        rfl (outerEnv depth values)
      change lintegral _ (fun table => (Interpretation.ofBuildable (Sites.context valueType
          environment depth) resultType rest built).meaning.kernel
          (Renaming.eval base (insertTable (key := key) depth) (insertEnv depth values
            (overlay (cacheValues cache values) table))) set) = _
      simp only [insertTable_eval]
      rw [lintegral_const, probability.univ_eq_one, ENNReal.mul_one]
      rfl
  | depth, .read keyValue keyPure next, built, cache, cacheMeasurable, values, set,
      setMeasurable => by
      have keyBuilt := (Bool.and_eq_true_iff.mp built).1
      have nextBuilt := (Bool.and_eq_true_iff.mp built).2
      have keyMeasurable : ValueMeasurable (Sites.context valueType environment depth)
          keyType.countable.firstOrder keyValue keyPure :=
        buildable_measurable keyType.countable.firstOrder keyValue keyPure keyBuilt
      have extendedMeasurable := extended_measurable keyType valueType keyValue keyPure
        keyMeasurable cache cacheMeasurable
      have extendedValues : ∀ value : result.denote base,
          cacheValues (newEntry valueType.total keyValue keyPure :: cache.map Cached.weaken) (value, values) = ((keyValue.eval base keyPure values), value) :: (cacheValues cache values) := fun value => by
        change (_ :: cacheValues (cache.map Cached.weaken) (value, values)) = _
        rw [cacheValues_weaken]
        congr 1
        exact Prod.ext (weaken_eval keyValue keyPure _ value values) rfl
      have induction := fun value : result.denote base =>
        chain_sound keyType valueType comparable bodyInterpretation next nextBuilt _
          extendedMeasurable (value, values) setMeasurable
      -- The source reads the overlay at the key, then continues.
      have sourceStep : ∀ table, (Chain.sourceMeaning (environment := environment) (resultType := resultType) keyType valueType
          (.read keyValue keyPure next) built).meaning.kernel
            (insertEnv depth values (overlay (cacheValues cache values) table)) set =
          (next.sourceMeaning (environment := environment) (resultType := resultType) keyType valueType nextBuilt).meaning.kernel
            (insertEnv (depth + 1) (overlay (cacheValues cache values) table (keyValue.eval base keyPure values), values) (overlay (cacheValues cache values) table))
            set := fun table => by
        change ((Meaning.ret _ _).bind _).kernel _ set = _
        rw [Meaning.ret_bind_apply, read_eval keyValue keyPure]
        rfl
      -- The rewrite looks the key up, then continues.
      have programStep : (Chain.programMeaning (environment := environment) (resultType := resultType) keyType valueType
          comparable bodyInterpretation (.read keyValue keyPure next) built cache
          cacheMeasurable).meaning.kernel values set =
          lintegral (Sum.elim (fun value => Measure.dirac valueType.space value)
            (fun _ => bodyInterpretation.meaning.kernel ((keyValue.eval base keyPure values), outerEnv depth values))
            (((cachedAt (cacheValues cache values) (keyValue.eval base keyPure values)).map Sum.inl).getD (Sum.inr ())))
            (fun value => (next.programMeaning (environment := environment) (resultType := resultType) keyType valueType
              comparable bodyInterpretation nextBuilt (newEntry valueType.total keyValue keyPure :: cache.map Cached.weaken) extendedMeasurable).meaning.kernel
              (value, values) set) := by
        change (Meaning.bind _ _).kernel values set = _
        rw [Meaning.bind_apply, Measure.bind_apply _ _ setMeasurable]
        erw [Meaning.sumCases_apply valueType FirstOrder.unit _ (cacheLookup_measurable keyType
          valueType comparable keyValue keyPure keyMeasurable cache cacheMeasurable),
          cacheLookup_eval]
        refine congrArg (fun measure => lintegral measure _) ?_
        cases ((cachedAt (cacheValues cache values) (keyValue.eval base keyPure values)).map Sum.inl).getD (Sum.inr ()) with
        | inl value => rfl
        | inr point =>
            cases point
            exact congrArg bodyInterpretation.meaning.kernel (keySubst_eval keyValue keyPure
              (keySubst_measurable (environment := environment) keyType valueType keyValue keyPure
                keyMeasurable).pure values)
      have programMeasurable : ENNRealMeasurable valueType.space (fun value =>
          (next.programMeaning (environment := environment) (resultType := resultType) keyType valueType comparable
            bodyInterpretation nextBuilt (newEntry valueType.total keyValue keyPure :: cache.map Cached.weaken) extendedMeasurable).meaning.kernel (value, values) set) :=
        ENNRealMeasurable.comp ((next.programMeaning (environment := environment) (resultType := resultType) keyType valueType
          comparable bodyInterpretation nextBuilt (newEntry valueType.total keyValue keyPure :: cache.map Cached.weaken) extendedMeasurable).meaning.kernel.measurable
          setMeasurable)
          (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ values))
      rw [programStep]
      cases hit : cachedAt (cacheValues cache values) (keyValue.eval base keyPure values) with
      | some value =>
          have read : ∀ table, overlay (cacheValues cache values) table (keyValue.eval base keyPure values) = value := fun table => by
            rw [overlay_apply, hit]
            rfl
          show _ = lintegral (Measure.dirac valueType.space value) _
          rw [lintegral_dirac _ _ programMeasurable, ← induction value]
          refine lintegral_congr _ fun table => ?_
          rw [sourceStep, read, extendedValues]
          change _ = (next.sourceMeaning (environment := environment) (resultType := resultType) keyType valueType
            nextBuilt).meaning.kernel (insertEnv (depth + 1) (value, values)
              (Pi.replace (overlay (cacheValues cache values) table) (keyValue.eval base keyPure values) value)) set
          rw [← read table, replace_self]
      | none =>
          have read : ∀ table, overlay (cacheValues cache values) table (keyValue.eval base keyPure values) = table (keyValue.eval base keyPure values) := fun table => by
            rw [overlay_apply, hit]
            rfl
          show _ = lintegral (bodyInterpretation.meaning.kernel ((keyValue.eval base keyPure values), outerEnv depth values)) _
          have integrandMeasurable : ENNRealMeasurable
              (Space.product valueType.space (Space.pi fun _ : key.denote base => valueType.space))
              (fun pair => (next.sourceMeaning (environment := environment) (resultType := resultType) keyType valueType
                nextBuilt).meaning.kernel (insertEnv (depth + 1) (pair.1, values)
                  (Pi.replace (overlay (cacheValues cache values) pair.2) (keyValue.eval base keyPure values) pair.1)) set) :=
            ENNRealMeasurable.comp ((next.sourceMeaning (environment := environment) (resultType := resultType) keyType valueType
              nextBuilt).meaning.kernel.measurable setMeasurable)
              (Space.pair_measurable (Space.first_measurable _ _)
                (MeasurableMap.comp (insertEnv_measurable (environment := environment) keyType valueType depth values)
                  (MeasurableMap.comp (Pi.replace_measurable (keyValue.eval base keyPure values))
                    (Space.pair_measurable
                      (MeasurableMap.comp (overlay_measurable (cacheValues cache values)) (Space.second_measurable _ _))
                      (Space.first_measurable _ _)))))
          have tableProbability := (bodyInterpretation.mem keyType
            (environment := environment)).meaning.probability rfl (outerEnv depth values)
          have lawProbability := bodyInterpretation.meaning.probability rfl
            ((keyValue.eval base keyPure values), outerEnv depth values)
          have lazy := Pi.IsProduct.lintegral_read
            (Interpretation.mem_isProduct keyType bodyInterpretation (environment := environment)
              (outerEnv depth values)) (keyValue.eval base keyPure values)
            (Measure.SigmaFinite.ofFinite tableProbability.to_finite).toSFinite
            (Measure.SigmaFinite.ofFinite lawProbability.to_finite).toSFinite
            integrandMeasurable fun value table => by
              try simp only
              rw [overlay_replace]
          refine Eq.trans ?_ (lazy.trans (lintegral_congr _ fun value => ?_))
          · refine lintegral_congr _ fun table => ?_
            rw [sourceStep, read]
            change _ = (next.sourceMeaning (environment := environment) (resultType := resultType) keyType valueType
              nextBuilt).meaning.kernel (insertEnv (depth + 1) (table (keyValue.eval base keyPure values), values)
                (Pi.replace (overlay (cacheValues cache values) table) (keyValue.eval base keyPure values) (table (keyValue.eval base keyPure values)))) set
            rw [← read table, replace_self]
          · rw [← induction value, extendedValues]
            rfl

/-- A program `memAdaptive` rewrites has the source's kernel, at any
interpretations of the two. Every key and the code after the chain must be
buildable; on a closed program the rewrite and that check both close by `rfl`
and `decide`. -/
@[trust_claim] theorem memAdaptive_sound {keyType : Key key} {body : Code (key :: outer) .prob result}
    {continuation : Code (Ty.arrow key result :: outer) grade ty}
    {rewritten : Code outer (Grade.join .prob grade) ty}
    (rewrote : memAdaptive (.bind (.mem keyType body) continuation) = .ok rewritten)
    (built : ((chain? adaptiveLimit (depth := 0) continuation).toOption.map
      fun found => found.1.buildable) = some true)
    {environment : FirstOrderContext outer} {resultType : FirstOrder ty}
    (valueType : FirstOrder result)
    (source : Interpretation environment resultType (.bind (.mem keyType body) continuation))
    (target : Interpretation environment resultType rewritten) :
    ⟦target⟧ = ⟦source⟧ := by
  -- `memAdaptive` reduces on a memo allocation by unfolding alone.
  replace rewrote : (if comparable : Comparable keyType = true then
      if resultTotal : result.total = true then
        (chain? adaptiveLimit (depth := 0) continuation).map fun found =>
          found.1.program keyType comparable resultTotal body []
      else .error _
    else .error _) = Except.ok rewritten := rewrote
  split at rewrote
  · rename_i comparable
    split at rewrote
    · cases recognized : chain? adaptiveLimit (depth := 0) continuation with
      | error message =>
          rw [recognized] at rewrote
          cases rewrote
      | ok found =>
          rw [recognized] at rewrote
          cases rewrote
          rw [recognized] at built
          have chainBuilt : found.1.buildable = true := Option.some.inj built
          obtain ⟨found, reconstructed⟩ := found
          subst reconstructed
          obtain ⟨_, _, _, tableStep, _, _⟩ := source.derivation
          obtain ⟨bodyMeaning, bodyStep, _⟩ := tableStep
          let bodyInterpretation : Interpretation (FirstOrderContext.cons
              keyType.countable.firstOrder environment) valueType body := ⟨bodyMeaning, bodyStep⟩
          let table := bodyInterpretation.mem keyType (environment := environment)
          show target.meaning.kernel = source.meaning.kernel
          rw [Interpretation.unique target (found.programMeaning (environment := environment) (resultType := resultType) keyType
              valueType comparable bodyInterpretation chainBuilt [] fun _ member => nomatch member),
            Interpretation.unique source (table.bind
              (found.sourceMeaning (environment := environment) (resultType := resultType) keyType valueType chainBuilt))]
          apply Kernel.ext
          intro values
          apply Measure.ext
          intro set setMeasurable
          rw [← chain_sound keyType valueType comparable bodyInterpretation found chainBuilt []
            (fun _ member => nomatch member) values setMeasurable]
          change _ = (Meaning.bind _ _).kernel values set
          rw [Meaning.bind_apply, Measure.bind_apply _ _ setMeasurable]
          rfl
    · cases rewrote
  · cases rewrote

end RePPL.Ag.Memo
