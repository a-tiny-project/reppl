module

public import Init

set_option autoImplicit false

namespace Probability.Measure.Kernel.Demand
public section

universe u v w z

inductive Reader (κ : Type u) (β : Type v) (α : Type w) where
  | ret (value : α)
  | ask (key : κ) (next : β → Reader κ β α)

namespace Reader

variable {κ : Type u} {β : Type v} {α : Type w} {σ : Type z}

@[expose] def eval : Reader κ β α → (κ → β) → α
  | .ret value, _ => value
  | .ask key next, table => (next (table key)).eval table

@[expose] def run (demand : κ → σ → β × σ) : Reader κ β α → σ → α × σ
  | .ret value, state => (value, state)
  | .ask key next, state =>
      let result := demand key state
      (next result.1).run demand result.2

theorem run_congr (first second : κ → σ → β × σ) (invariant : σ → Prop)
    (preserved : ∀ key state, invariant state → invariant (first key state).2)
    (same : ∀ key state, invariant state → first key state = second key state)
    (reader : Reader κ β α) (state : σ) (valid : invariant state) :
    reader.run first state = reader.run second state := by
  induction reader generalizing state with
  | ret value => rfl
  | ask key next ih =>
      rw [run, run, ← same key state valid]
      exact ih _ _ (preserved key state valid)

theorem run_correct (demand : κ → σ → β × σ) (table : κ → β)
    (invariant : σ → Prop)
    (correct : ∀ key state, invariant state →
      (demand key state).1 = table key ∧ invariant (demand key state).2)
    (reader : Reader κ β α) (state : σ) (valid : invariant state) :
    (reader.run demand state).1 = reader.eval table ∧ invariant (reader.run demand state).2 := by
  induction reader generalizing state with
  | ret value => exact ⟨rfl, valid⟩
  | ask key next ih =>
      obtain ⟨value, preserved⟩ := correct key state valid
      have result := ih (demand key state).1 (demand key state).2 preserved
      simpa only [run, eval, value] using result


theorem run_invariant (demand : κ → σ → β × σ) (invariant : σ → Prop)
    (preserved : ∀ key state, invariant state → invariant (demand key state).2)
    (reader : Reader κ β α) (state : σ) (valid : invariant state) :
    invariant (reader.run demand state).2 := by
  induction reader generalizing state with
  | ret value => exact valid
  | ask key next ih => exact ih _ _ (preserved key state valid)

end Reader

abbrev Cache (κ : Type u) (β : Type v) := List (κ × β)

namespace Cache

variable {κ : Type u} {β : Type v}

@[expose] def Agrees (cache : Cache κ β) (table : κ → β) : Prop :=
  ∀ key value, (key, value) ∈ cache → value = table key

@[expose] def lookup [DecidableEq κ] : Cache κ β → κ → Option β
  | [], _ => none
  | (other, value) :: rest, key => if key = other then some value else lookup rest key

theorem lookup_agrees [DecidableEq κ] {cache : Cache κ β} {table : κ → β}
    (valid : cache.Agrees table) {key : κ} {value : β}
    (hit : cache.lookup key = some value) : value = table key := by
  induction cache with
  | nil => cases hit
  | cons head rest ih =>
      rcases head with ⟨other, stored⟩
      by_cases same : key = other
      · simp only [lookup, same, ↓reduceIte, Option.some.injEq] at hit
        subst key
        subst value
        exact valid other stored (List.Mem.head _)
      · simp only [lookup, same, ↓reduceIte] at hit
        exact ih (fun k v h => valid k v (List.Mem.tail _ h)) hit

theorem agrees_cons {cache : Cache κ β} {table : κ → β}
    (valid : cache.Agrees table) (key : κ) :
    Agrees ((key, table key) :: cache) table := by
  intro other value member
  cases member with
  | head => rfl
  | tail _ member => exact valid other value member

end Cache

variable {κ : Type u} {β : Type v} {ε : Type w}

@[expose] def fetch [DecidableEq κ] (below : κ → κ → Prop) (wellFounded : WellFounded below)
    (body : (key : κ) → Reader {other : κ // below other key} β (ε → β))
    (seeds : κ → ε) : κ → Cache κ β → β × Cache κ β :=
  wellFounded.fix fun key previous cache =>
    match cache.lookup key with
    | some value => (value, cache)
    | none =>
        let result := (body key).run (fun other => previous other.1 other.2) cache
        let value := result.1 (seeds key)
        (value, (key, value) :: result.2)

theorem fetch_eq [DecidableEq κ] (below : κ → κ → Prop) (wellFounded : WellFounded below)
    (body : (key : κ) → Reader {other : κ // below other key} β (ε → β))
    (seeds : κ → ε) (key : κ) (cache : Cache κ β) :
    fetch below wellFounded body seeds key cache =
      match cache.lookup key with
      | some value => (value, cache)
      | none =>
          let result := (body key).run (fun other => fetch below wellFounded body seeds other.1) cache
          let value := result.1 (seeds key)
          (value, (key, value) :: result.2) := by
  conv => lhs; unfold fetch; rw [WellFounded.fix_eq]
  rfl

@[expose] def Resolves [DecidableEq κ] (below : κ → κ → Prop)
    (body : (key : κ) → Reader {other : κ // below other key} β (ε → β))
    (seeds : κ → ε) (table : κ → β) (cache : Cache κ β) : Prop :=
  ∀ key, table key = match cache.lookup key with
    | some value => value
    | none => (body key).eval (fun other => table other.1) (seeds key)

private theorem resolves_of_agrees [DecidableEq κ] (below : κ → κ → Prop)
    (body : (key : κ) → Reader {other : κ // below other key} β (ε → β))
    (seeds : κ → ε) (table : κ → β)
    (unfolding : ∀ key, table key = (body key).eval (fun other => table other.1) (seeds key))
    (cache : Cache κ β) (valid : cache.Agrees table) :
    Resolves below body seeds table cache := by
  intro key
  cases found : cache.lookup key with
  | some value => exact (Cache.lookup_agrees valid found).symm
  | none => exact unfolding key

private theorem fetch_correct_of [DecidableEq κ] (below : κ → κ → Prop) (wellFounded : WellFounded below)
    (body : (key : κ) → Reader {other : κ // below other key} β (ε → β))
    (seeds : κ → ε) (table : κ → β) (invariant : Cache κ β → Prop)
    (read : ∀ cache, invariant cache → Resolves below body seeds table cache)
    (save : ∀ key initial, invariant initial → Cache.lookup initial key = none →
      ∀ final, invariant final → invariant ((key, table key) :: final))
    (key : κ) (cache : Cache κ β) (valid : invariant cache) :
    (fetch below wellFounded body seeds key cache).1 = table key ∧
      invariant (fetch below wellFounded body seeds key cache).2 := by
  induction key using wellFounded.induction generalizing cache with
  | h key ih =>
      rw [fetch_eq]
      have resolved := read cache valid key
      cases found : cache.lookup key <;> rw [found] at resolved
      · have result := Reader.run_correct
          (fun other : {other : κ // below other key} => fetch below wellFounded body seeds other.1)
          (fun other => table other.1) invariant
          (fun other cache valid => ih other.1 other.2 cache valid) (body key) cache valid
        dsimp only at resolved ⊢
        rw [result.1, ← resolved]
        exact ⟨rfl, save key cache valid found _ result.2⟩
      · exact ⟨resolved.symm, valid⟩

theorem fetch_correct [DecidableEq κ] (below : κ → κ → Prop) (wellFounded : WellFounded below)
    (body : (key : κ) → Reader {other : κ // below other key} β (ε → β))
    (seeds : κ → ε) (table : κ → β)
    (unfolding : ∀ key, table key = (body key).eval (fun other => table other.1) (seeds key))
    (key : κ) (cache : Cache κ β) (valid : cache.Agrees table) :
    (fetch below wellFounded body seeds key cache).1 = table key ∧
      (fetch below wellFounded body seeds key cache).2.Agrees table :=
  fetch_correct_of below wellFounded body seeds table (fun state => state.Agrees table)
    (resolves_of_agrees below body seeds table unfolding)
    (fun key _ _ _ _ held => Cache.agrees_cons held key) key cache valid

theorem fetch_preserves [DecidableEq κ] (below : κ → κ → Prop) (wellFounded : WellFounded below)
    (body : (key : κ) → Reader {other : κ // below other key} β (ε → β))
    (seeds : κ → ε) (key : κ) (cache : Cache κ β) :
    ∀ entry ∈ cache, entry ∈ (fetch below wellFounded body seeds key cache).2 := by
  induction key using wellFounded.induction generalizing cache with
  | h key ih =>
      rw [fetch_eq]
      cases found : cache.lookup key with
      | some value => exact fun _ member => member
      | none =>
          have preserved := Reader.run_invariant
            (fun other : {other : κ // below other key} => fetch below wellFounded body seeds other.1)
            (fun state : Cache κ β => ∀ entry ∈ cache, entry ∈ state)
            (fun other state valid entry member => ih other.1 other.2 state entry (valid entry member))
            (body key) cache (fun _ member => member)
          exact fun entry member => List.Mem.tail _ (preserved entry member)

theorem fetch_closed [DecidableEq κ] (below : κ → κ → Prop) (wellFounded : WellFounded below)
    (body : (key : κ) → Reader {other : κ // below other key} β (ε → β))
    (seeds : κ → ε) (allowed : κ → Prop)
    (closed : ∀ key, allowed key → ∀ other, below other key → allowed other)
    (key : κ) (atKey : allowed key) (cache : Cache κ β)
    (valid : ∀ entry ∈ cache, allowed entry.1) :
    ∀ entry ∈ (fetch below wellFounded body seeds key cache).2, allowed entry.1 := by
  induction key using wellFounded.induction generalizing cache with
  | h key ih =>
      rw [fetch_eq]
      cases found : cache.lookup key with
      | some value => exact valid
      | none =>
          have preserved := Reader.run_invariant
            (fun other : {other : κ // below other key} => fetch below wellFounded body seeds other.1)
            (fun state : Cache κ β => ∀ entry ∈ state, allowed entry.1)
            (fun other state valid => ih other.1 other.2 (closed key atKey other.1 other.2) state valid)
            (body key) cache valid
          intro entry member
          cases member with
          | head => exact atKey
          | tail _ member => exact preserved entry member

variable {α : Type z}

@[expose] def run [DecidableEq κ] (below : κ → κ → Prop) (wellFounded : WellFounded below)
    (body : (key : κ) → Reader {other : κ // below other key} β (ε → β))
    (seeds : κ → ε) (client : Reader κ β α) (cache : Cache κ β) : α × Cache κ β :=
  client.run (fetch below wellFounded body seeds) cache

theorem run_correct [DecidableEq κ] (below : κ → κ → Prop) (wellFounded : WellFounded below)
    (body : (key : κ) → Reader {other : κ // below other key} β (ε → β))
    (seeds : κ → ε) (table : κ → β)
    (unfolding : ∀ key, table key = (body key).eval (fun other => table other.1) (seeds key))
    (client : Reader κ β α) (cache : Cache κ β) (valid : cache.Agrees table) :
    (run below wellFounded body seeds client cache).1 = client.eval table ∧
      (run below wellFounded body seeds client cache).2.Agrees table :=
  Reader.run_correct (fetch below wellFounded body seeds) table
    (fun cache : Cache κ β => cache.Agrees table)
    (fun key cache valid => fetch_correct below wellFounded body seeds table unfolding key cache valid)
    client cache valid

theorem run_empty [DecidableEq κ] (below : κ → κ → Prop) (wellFounded : WellFounded below)
    (body : (key : κ) → Reader {other : κ // below other key} β (ε → β))
    (seeds : κ → ε) (table : κ → β)
    (unfolding : ∀ key, table key = (body key).eval (fun other => table other.1) (seeds key))
    (client : Reader κ β α) :
    (run below wellFounded body seeds client []).1 = client.eval table :=
  (run_correct below wellFounded body seeds table unfolding client []
    (fun _ _ member => nomatch member)).1

namespace Reader

variable {ι : Type u} {δ : Type v} {γ : Type w}

@[expose] def Avoids (key : ι) : Reader ι δ γ → Prop
  | .ret _ => True
  | .ask other next => other ≠ key ∧ ∀ value, Avoids key (next value)

@[expose] def NoRepeat : Reader ι δ γ → Prop
  | .ret _ => True
  | .ask key next => ∀ value, (next value).Avoids key ∧ (next value).NoRepeat

end Reader

namespace Reader

variable {κ : Type u} {β : Type v} {α : Type w} {ι : Type z}

@[expose] def rekey (encode : κ → ι) : Reader κ β α → Reader ι β α
  | .ret value => .ret value
  | .ask key next => .ask (encode key) (fun value => (next value).rekey encode)

theorem eval_rekey (encode : κ → ι) (reader : Reader κ β α) (table : ι → β) :
    (reader.rekey encode).eval table = reader.eval (fun key => table (encode key)) := by
  induction reader with
  | ret value => rfl
  | ask key next ih => exact ih (table (encode key))

theorem avoids_rekey (encode : κ → ι) (injective : Function.Injective encode)
    (reader : Reader κ β α) (key : κ) (avoids : reader.Avoids key) :
    (reader.rekey encode).Avoids (encode key) := by
  induction reader with
  | ret value => trivial
  | ask other next ih =>
      exact ⟨fun same => avoids.1 (injective same), fun value => ih value (avoids.2 value)⟩

theorem noRepeat_rekey (encode : κ → ι) (injective : Function.Injective encode)
    (reader : Reader κ β α) (fresh : reader.NoRepeat) :
    (reader.rekey encode).NoRepeat := by
  induction reader with
  | ret value => trivial
  | ask key next ih =>
      exact fun value => ⟨avoids_rekey encode injective _ key (fresh value).1, ih value (fresh value).2⟩

end Reader

namespace Reader

variable {ι : Type u} {δ : Type v} {γ : Type w} {η : Type z}

@[expose] def bind : Reader ι δ γ → (γ → Reader ι δ η) → Reader ι δ η
  | .ret value, next => next value
  | .ask key branch, next => .ask key (fun value => (branch value).bind next)

theorem bind_ret (reader : Reader ι δ γ) : reader.bind .ret = reader := by
  induction reader with
  | ret value => rfl
  | ask key branch ih => exact congrArg (Reader.ask key) (funext ih)

theorem eval_bind (reader : Reader ι δ γ) (next : γ → Reader ι δ η) (table : ι → δ) :
    (reader.bind next).eval table = (next (reader.eval table)).eval table := by
  induction reader with
  | ret value => rfl
  | ask key branch ih => exact ih (table key)

@[expose] def tabulate (keys : List ι) : Reader ι δ (List δ) := gather keys [] where
  gather : List ι → List δ → Reader ι δ (List δ)
    | [], seen => .ret seen.reverse
    | key :: rest, seen => .ask key fun value => gather rest (value :: seen)

theorem eval_tabulate (keys : List ι) (table : ι → δ) :
    (tabulate keys).eval table = keys.map table := by
  have read (seen : List δ) : (tabulate.gather keys seen).eval table = seen.reverse ++ keys.map table := by
    induction keys generalizing seen with
    | nil => simp [tabulate.gather, eval]
    | cons key keys ih =>
        rw [tabulate.gather, eval, ih, List.reverse_cons, List.append_assoc]
        rfl
  exact read []

@[expose] def Trace (held : List ι) : Reader ι δ γ → (γ → List ι → Prop) → Prop
  | .ret value, post => post value held
  | .ask key next, post => key ∉ held ∧ ∀ value, Trace (key :: held) (next value) post

theorem trace_mono (reader : Reader ι δ γ) (held : List ι)
    (first second : γ → List ι → Prop) (implies : ∀ value keys, first value keys → second value keys)
    (valid : reader.Trace held first) : reader.Trace held second := by
  induction reader generalizing held with
  | ret value => exact implies value held valid
  | ask key next ih => exact ⟨valid.1, fun value => ih value _ (valid.2 value)⟩

theorem trace_bind (reader : Reader ι δ γ) (next : γ → Reader ι δ η)
    (held : List ι) (first : γ → List ι → Prop) (post : η → List ι → Prop)
    (valid : reader.Trace held first)
    (continuation : ∀ value keys, first value keys → (next value).Trace keys post) :
    (reader.bind next).Trace held post := by
  induction reader generalizing held with
  | ret value => exact continuation value held valid
  | ask key branch ih => exact ⟨valid.1, fun value => ih value _ (valid.2 value)⟩

universe a b c
variable {κ' : Type a} {β' : Type b} {σ' : Type c}

theorem run_bind (reader : Reader ι δ γ) (next : γ → Reader ι δ η)
    (demand : ι → σ' → δ × σ') (state : σ') :
    (reader.bind next).run demand state =
      (next (reader.run demand state).1).run demand (reader.run demand state).2 := by
  induction reader generalizing state with
  | ret value => rfl
  | ask key branch ih => exact ih _ _

@[expose] def traverse (demand : κ' → σ' → Reader ι δ (β' × σ')) :
    Reader κ' β' γ → σ' → Reader ι δ (γ × σ')
  | .ret value, state => .ret (value, state)
  | .ask key next, state => (demand key state).bind
      (fun result => (next result.1).traverse demand result.2)

theorem eval_traverse (demand : κ' → σ' → Reader ι δ (β' × σ'))
    (reader : Reader κ' β' γ) (state : σ') (table : ι → δ) :
    (reader.traverse demand state).eval table =
      reader.run (fun key state => (demand key state).eval table) state := by
  induction reader generalizing state with
  | ret value => rfl
  | ask key next ih =>
      rw [traverse, eval_bind]
      exact ih _ _

theorem traverse_trace (demand : κ' → σ' → Reader ι δ (β' × σ'))
    (keys : σ' → List ι) (invariant : σ' → Prop)
    (correct : ∀ key state, invariant state →
      (demand key state).Trace (keys state) (fun result held => keys result.2 = held ∧ invariant result.2))
    (reader : Reader κ' β' γ) (state : σ') (valid : invariant state) :
    (reader.traverse demand state).Trace (keys state)
      (fun result held => keys result.2 = held ∧ invariant result.2) := by
  induction reader generalizing state with
  | ret value => exact ⟨rfl, valid⟩
  | ask key next ih =>
      apply trace_bind _ _ _ _ _ (correct key state valid)
      intro result held h
      rw [← h.1]
      exact ih _ _ h.2

end Reader

@[expose] noncomputable def program [DecidableEq κ] (below : κ → κ → Prop) (wellFounded : WellFounded below)
    (body : (key : κ) → Reader {other : κ // below other key} β (ε → β)) :
    κ → Cache κ β → Reader κ ε (β × Cache κ β) :=
  wellFounded.fix fun key previous cache =>
    match cache.lookup key with
    | some value => .ret (value, cache)
    | none => ((body key).traverse (fun other => previous other.1 other.2) cache).bind
        fun result => .ask key fun seed =>
          let value := result.1 seed
          .ret (value, (key, value) :: result.2)

theorem program_eq [DecidableEq κ] (below : κ → κ → Prop) (wellFounded : WellFounded below)
    (body : (key : κ) → Reader {other : κ // below other key} β (ε → β))
    (key : κ) (cache : Cache κ β) :
    program below wellFounded body key cache =
      match cache.lookup key with
      | some value => .ret (value, cache)
      | none => ((body key).traverse (fun other => program below wellFounded body other.1) cache).bind
          fun result => .ask key fun seed =>
            let value := result.1 seed
            .ret (value, (key, value) :: result.2) := by
  conv => lhs; unfold program; rw [WellFounded.fix_eq]
  rfl

theorem program_eval [DecidableEq κ] (below : κ → κ → Prop) (wellFounded : WellFounded below)
    (body : (key : κ) → Reader {other : κ // below other key} β (ε → β))
    (seeds : κ → ε) (key : κ) (cache : Cache κ β) :
    (program below wellFounded body key cache).eval seeds =
      fetch below wellFounded body seeds key cache := by
  induction key using wellFounded.induction generalizing cache with
  | h key ih =>
      rw [program_eq, fetch_eq]
      cases found : cache.lookup key with
      | some value => rfl
      | none =>
          rw [Reader.eval_bind, Reader.eval_traverse]
          have same : (fun (other : {other : κ // below other key}) state =>
              (program below wellFounded body other.1 state).eval seeds) =
              (fun (other : {other : κ // below other key}) => fetch below wellFounded body seeds other.1) :=
            funext fun other => funext fun state => ih other.1 other.2 state
          rw [same]
          rfl

namespace Cache

variable {κ : Type u} {β : Type v}

@[expose] def keys (cache : Cache κ β) : List κ := cache.map Prod.fst

theorem lookup_none [DecidableEq κ] (cache : Cache κ β) (key : κ) :
    cache.lookup key = none ↔ key ∉ cache.keys := by
  induction cache with
  | nil => simp [lookup, keys]
  | cons head rest ih =>
      rcases head with ⟨other, value⟩
      by_cases same : key = other
      · simp [lookup, keys, same]
      · simpa [lookup, keys, same] using ih

end Cache

theorem program_trace [DecidableEq κ] (below : κ → κ → Prop) (wellFounded : WellFounded below)
    (transitive : ∀ {first second third}, below first second → below second third → below first third)
    (body : (key : κ) → Reader {other : κ // below other key} β (ε → β))
    (key : κ) (cache : Cache κ β) (allowed : κ → Prop)
    (atKey : allowed key) (lower : ∀ other, below other key → allowed other)
    (valid : ∀ entry ∈ cache.keys, allowed entry) :
    (program below wellFounded body key cache).Trace cache.keys
      (fun result held => result.2.keys = held ∧ ∀ entry ∈ result.2.keys, allowed entry) := by
  induction key using wellFounded.induction generalizing cache allowed with
  | h key ih =>
      rw [program_eq]
      cases found : cache.lookup key with
      | some value => exact ⟨rfl, valid⟩
      | none =>
          have different (other : κ) (lt : below other key) : other ≠ key := by
            intro equal
            subst other
            exact wellFounded.induction (C := fun point => ¬ below point point) key
              (fun point ih self => ih point self self) lt
          have prepared := Reader.traverse_trace
            (fun other : {other : κ // below other key} => program below wellFounded body other.1)
            Cache.keys (fun state : Cache κ β => ∀ entry ∈ state.keys, allowed entry ∧ entry ≠ key)
            (fun other state good => ih other.1 other.2 state (fun entry => allowed entry ∧ entry ≠ key)
              ⟨lower other.1 other.2, different other.1 other.2⟩
              (fun entry lt => ⟨lower entry (transitive lt other.2), different entry (transitive lt other.2)⟩)
              good)
            (body key) cache
            (fun entry member => ⟨valid entry member, fun same =>
              (Cache.lookup_none cache key).mp found (same ▸ member)⟩)
          apply Reader.trace_bind _ _ _ _ _ prepared
          intro result held h
          constructor
          · intro member
            have bad := (h.2 key (h.1.symm ▸ member)).2
            exact bad rfl
          · intro seed
            refine ⟨?_, ?_⟩
            · change key :: result.2.keys = key :: held
              rw [h.1]
            · intro entry member
              change entry ∈ key :: result.2.keys at member
              cases member with
              | head => exact atKey
              | tail _ member => exact (h.2 entry member).1

namespace Reader

variable {ι : Type u} {δ : Type v} {γ : Type w}

theorem trace_avoids (reader : Reader ι δ γ) (held : List ι)
    (post : γ → List ι → Prop) (valid : reader.Trace held post) :
    ∀ key ∈ held, reader.Avoids key := by
  induction reader generalizing held with
  | ret value => exact fun _ _ => trivial
  | ask other next ih =>
      intro key member
      exact ⟨fun same => valid.1 (same ▸ member),
        fun value => ih value _ (valid.2 value) key (List.Mem.tail _ member)⟩

theorem trace_noRepeat (reader : Reader ι δ γ) (held : List ι)
    (post : γ → List ι → Prop) (valid : reader.Trace held post) : reader.NoRepeat := by
  induction reader generalizing held with
  | ret value => trivial
  | ask key next ih =>
      exact fun value => ⟨trace_avoids _ _ post (valid.2 value) key (List.Mem.head _),
        ih value _ (valid.2 value)⟩

end Reader

@[expose] noncomputable def clientProgram [DecidableEq κ] (below : κ → κ → Prop)
    (wellFounded : WellFounded below)
    (body : (key : κ) → Reader {other : κ // below other key} β (ε → β))
    (client : Reader κ β α) (cache : Cache κ β) : Reader κ ε (α × Cache κ β) :=
  client.traverse (program below wellFounded body) cache

theorem clientProgram_eval [DecidableEq κ] (below : κ → κ → Prop)
    (wellFounded : WellFounded below)
    (body : (key : κ) → Reader {other : κ // below other key} β (ε → β))
    (seeds : κ → ε) (client : Reader κ β α) (cache : Cache κ β) :
    (clientProgram below wellFounded body client cache).eval seeds =
      run below wellFounded body seeds client cache := by
  unfold clientProgram
  rw [Reader.eval_traverse]
  have same : (fun key state => (program below wellFounded body key state).eval seeds) =
      fetch below wellFounded body seeds :=
    funext fun key => funext fun state => program_eval below wellFounded body seeds key state
  rw [same]
  rfl

theorem clientProgram_trace [DecidableEq κ] (below : κ → κ → Prop)
    (wellFounded : WellFounded below)
    (transitive : ∀ {first second third}, below first second → below second third → below first third)
    (body : (key : κ) → Reader {other : κ // below other key} β (ε → β))
    (client : Reader κ β α) (cache : Cache κ β) :
    (clientProgram below wellFounded body client cache).Trace cache.keys
      (fun result held => result.2.keys = held) := by
  have valid := Reader.traverse_trace (program below wellFounded body) Cache.keys (fun state => ∀ entry ∈ (state : Cache κ β).keys, True)
    (fun key state _ => program_trace below wellFounded transitive body key state
      (fun _ => True) trivial (fun _ _ => trivial) (fun _ _ => trivial)) client cache (fun _ _ => trivial)
  exact Reader.trace_mono _ _ _ _ (fun _ _ h => h.1) valid

theorem clientProgram_noRepeat [DecidableEq κ] (below : κ → κ → Prop)
    (wellFounded : WellFounded below)
    (transitive : ∀ {first second third}, below first second → below second third → below first third)
    (body : (key : κ) → Reader {other : κ // below other key} β (ε → β))
    (client : Reader κ β α) (cache : Cache κ β) :
    (clientProgram below wellFounded body client cache).NoRepeat :=
  Reader.trace_noRepeat _ _ _ (clientProgram_trace below wellFounded transitive body client cache)

@[expose] noncomputable def complete [DecidableEq κ] (below : κ → κ → Prop) (wellFounded : WellFounded below)
    (body : (key : κ) → Reader {other : κ // below other key} β (ε → β))
    (cache : Cache κ β) (seeds : κ → ε) : κ → β :=
  wellFounded.fix fun key previous =>
    match cache.lookup key with
    | some value => value
    | none => (body key).eval (fun other => previous other.1 other.2) (seeds key)

theorem complete_eq [DecidableEq κ] (below : κ → κ → Prop) (wellFounded : WellFounded below)
    (body : (key : κ) → Reader {other : κ // below other key} β (ε → β))
    (cache : Cache κ β) (seeds : κ → ε) (key : κ) :
    complete below wellFounded body cache seeds key =
      match cache.lookup key with
      | some value => value
      | none => (body key).eval (fun other => complete below wellFounded body cache seeds other.1) (seeds key) := by
  conv => lhs; unfold complete; rw [WellFounded.fix_eq]
  rfl

theorem complete_unique [DecidableEq κ] (below : κ → κ → Prop) (wellFounded : WellFounded below)
    (body : (key : κ) → Reader {other : κ // below other key} β (ε → β))
    (cache : Cache κ β) (seeds : κ → ε) (table : κ → β) (resolved : Resolves below body seeds table cache) :
    complete below wellFounded body cache seeds = table := by
  funext key
  induction key using wellFounded.induction with
  | h key ih =>
      have same : (fun other : {other : κ // below other key} =>
          complete below wellFounded body cache seeds other.1) = (fun other => table other.1) :=
        funext fun other => ih other.1 other.2
      rw [complete_eq, same]
      exact (resolved key).symm

theorem run_complete [DecidableEq κ] (below : κ → κ → Prop) (wellFounded : WellFounded below)
    (body : (key : κ) → Reader {other : κ // below other key} β (ε → β))
    (seeds : κ → ε) (client : Reader κ β α) (cache : Cache κ β) :
    let table := complete below wellFounded body cache seeds
    let result := run below wellFounded body seeds client cache
    result.1 = client.eval table ∧ complete below wellFounded body result.2 seeds = table ∧
      ∀ key value, cache.lookup key = some value → result.2.lookup key = some value := by
  let table := complete below wellFounded body cache seeds
  let invariant := fun state : Cache κ β =>
    Resolves below body seeds table state ∧
    ∀ key value, cache.lookup key = some value → state.lookup key = some value
  have save : ∀ key initial, invariant initial → Cache.lookup initial key = none →
      ∀ final, invariant final → invariant ((key, table key) :: final) := by
    intro key initial valid missing final held
    constructor
    · intro other
      by_cases same : other = key
      · simp only [same, Cache.lookup, ↓reduceIte]
      · simp only [Cache.lookup, same, ↓reduceIte]
        exact held.1 other
    · intro other value present
      have different : other ≠ key := by
        intro same
        subst other
        rw [valid.2 key value present] at missing
        cases missing
      simp only [Cache.lookup, different, ↓reduceIte]
      exact held.2 other value present
  have result := Reader.run_correct (fetch below wellFounded body seeds) table invariant
    (fetch_correct_of below wellFounded body seeds table invariant (fun _ h => h.1) save)
    client cache ⟨complete_eq below wellFounded body cache seeds, fun _ _ h => h⟩
  exact ⟨result.1, complete_unique below wellFounded body _ seeds table result.2.1, result.2.2⟩

@[expose] def replay [DecidableEq κ] (below : κ → κ → Prop) (wellFounded : WellFounded below)
    (body : (key : κ) → Reader {other : κ // below other key} β (ε → β))
    (table : κ → β) (client : Reader κ β α) (cache : Cache κ β) : α × Cache κ β :=
  run below wellFounded (fun key => (body key).bind fun _ => .ret id) table client cache

theorem replay_complete [DecidableEq κ] (below : κ → κ → Prop) (wellFounded : WellFounded below)
    (body : (key : κ) → Reader {other : κ // below other key} β (ε → β))
    (seeds : κ → ε) (client : Reader κ β α) (cache : Cache κ β) :
    replay below wellFounded body (complete below wellFounded body cache seeds) client cache =
      run below wellFounded body seeds client cache := by
  let table := complete below wellFounded body cache seeds
  let read := fun key => (body key).bind fun _ => .ret (id : β → β)
  let invariant := fun state => complete below wellFounded body state seeds = table
  have preserved (key state) (valid : invariant state) :
      invariant (fetch below wellFounded body seeds key state).2 :=
    (run_complete below wellFounded body seeds (.ask key .ret) state).2.1.trans valid
  have same (key state) (valid : invariant state) :
      fetch below wellFounded body seeds key state = fetch below wellFounded read table key state := by
    induction key using wellFounded.induction generalizing state with
    | h key ih =>
        have answer : (fetch below wellFounded body seeds key state).1 = table key :=
          (run_complete below wellFounded body seeds (.ask key .ret) state).1.trans (congrFun valid key)
        rw [fetch_eq] at answer
        rw [fetch_eq, fetch_eq]
        cases found : state.lookup key with
        | some value => rfl
        | none =>
            have requested := Reader.run_congr
              (fun other : {other : κ // below other key} => fetch below wellFounded body seeds other.1)
              (fun other => fetch below wellFounded read table other.1) invariant
              (fun other => preserved other.1) (fun other => ih other.1 other.2) (body key) state valid
            rw [found] at answer
            dsimp only [read]
            rw [Reader.run_bind, ← requested, Reader.run]
            dsimp only [id] at answer ⊢
            rw [answer]
  exact (Reader.run_congr _ _ invariant preserved same client cache rfl).symm

theorem program_holds [DecidableEq κ] (below : κ → κ → Prop) (wellFounded : WellFounded below)
    (body : (key : κ) → Reader {other : κ // below other key} β (ε → β))
    (seeds : κ → ε) (key : κ) (cache : Cache κ β) :
    let result := (program below wellFounded body key cache).eval seeds
    result.2.lookup key = some result.1 ∧
      ∀ other value, cache.lookup other = some value → result.2.lookup other = some value := by
  rw [program_eval]
  refine ⟨?_, (run_complete below wellFounded body seeds (.ask key .ret) cache).2.2⟩
  rw [fetch_eq]
  cases found : cache.lookup key <;> simp only [found, Cache.lookup, ↓reduceIte]

theorem complete_reference [DecidableEq κ] (below : κ → κ → Prop) (wellFounded : WellFounded below)
    (body : (key : κ) → Reader {other : κ // below other key} β (ε → β))
    (cache : Cache κ β) (seeds : κ → ε) (table : κ → β) (valid : cache.Agrees table)
    (unfolding : ∀ key, table key = (body key).eval (fun other => table other.1) (seeds key)) :
    complete below wellFounded body cache seeds = table :=
  complete_unique below wellFounded body cache seeds table
    (resolves_of_agrees below body seeds table unfolding cache valid)

theorem complete_congr_seeds [DecidableEq κ] (below : κ → κ → Prop) (wellFounded : WellFounded below)
    (body : (key : κ) → Reader {other : κ // below other key} β (ε → β))
    (cache : Cache κ β) (first second : κ → ε)
    (same : ∀ key, cache.lookup key = none → first key = second key) :
    complete below wellFounded body cache first = complete below wellFounded body cache second := by
  funext key
  induction key using wellFounded.induction with
  | h key ih =>
      rw [complete_eq, complete_eq]
      cases found : cache.lookup key with
      | some value => rfl
      | none =>
          rw [same key found]
          have equal : (fun other : {other : κ // below other key} =>
              complete below wellFounded body cache first other.1) =
              (fun other : {other : κ // below other key} =>
                complete below wellFounded body cache second other.1) :=
            funext fun other => ih other.1 other.2
          rw [equal]

end
end Probability.Measure.Kernel.Demand
