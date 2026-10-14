import RePPL.Ag.Law
import RePPL.Ch.HigherOrder.MemoChain.Observe

set_option autoImplicit false

/-! A memo chain's source allocates a memo table, its target carries a keyed
cache, and its cache-only form draws no table. They have one law, so an answer
to any request about the target or the cache-only form answers that request
about the source, with the same exhibit and ledger. -/

namespace RePPL.Ag.Templates

open Problib.QuasiBorel
open Ch Ch.HigherOrder

variable {context : Ctx} {input : Type} {aux result state observed : Ty}
  {m : MemoChain context input aux result state observed}
  {request : Request (LawFamily (environment context) (space observed))}
  (ys : List input) (ready : m.Ready ys)

/-- An answer about the chain that carries the cache answers the same request
about the chain that allocates the memo table. -/
@[macro_inline, trust_claim] def memAdaptive
    (answer : Answer (churchLawSubject context .sfin observed) request (m.target ys)) :
    Answer (churchLawSubject context .sfin observed) request (m.source ys) where
  exhibit := answer.exhibit
  ledger := answer.ledger
  holds := answer.holds.elim fun target held => held.elim fun witness held =>
    ⟨target, witness, ⟨MemoChain.source_interpretable ready, held.1.elim fun _ denotes =>
      denotes.trans (congrArg (Hom.comp _) (MemoChain.memChain_law ys ready))⟩, held.2⟩

@[trust_claim] theorem memAdaptive_exhibit
    (answer : Answer (churchLawSubject context .sfin observed) request (m.target ys)) :
    (memAdaptive ys ready answer).exhibit = answer.exhibit := rfl

@[trust_claim] theorem memAdaptive_ledger
    (answer : Answer (churchLawSubject context .sfin observed) request (m.target ys)) :
    (memAdaptive ys ready answer).ledger = answer.ledger := rfl

variable (observeCached : Val (Carried state result :: context) observed)
  (cachedI : Interpretable observeCached) (invariant : (space state).Carrier → Cache result → Prop)
  (start : ∀ x, SFinite.Concentrated (interpret m.start ready.start x) (invariant · []))
  (next : ∀ y (member : y ∈ ys) (v : (space result).Carrier)
    (ka : (space (.product .nat aux)).Carrier) (s : (space state).Carrier) (c : Cache result)
    (x : (environment context).Carrier), invariant s c →
    (∀ held, cacheRead c ka.1 = .inl held → v = held) →
    SFinite.Concentrated (interpret (m.next y) (ready.next y member) (v, (ka, (s, x))))
      (invariant · (cacheStep c ka.1 v)))
  (observe : ∀ (s : (space state).Carrier) (c : Cache result) (x : (environment context).Carrier)
    (t : (space (.arrow .nat result)).Carrier), invariant s c →
    interpret m.observe ready.observe (s, (overlay c t, x)) =
      interpret observeCached cachedI ((s, c), x))
  (answer : Answer (churchLawSubject context .sfin observed) request (m.cached observeCached ys))

/-- An answer about the chain observed through its cache alone, which draws no
memo table, answers the same request about the chain that allocates the table.
The premises are `MemoChain.memChain_observe`'s. -/
@[macro_inline, trust_claim] def memAdaptiveCached :
    Answer (churchLawSubject context .sfin observed) request (m.source ys) where
  exhibit := answer.exhibit
  ledger := answer.ledger
  holds := answer.holds.elim fun target held => held.elim fun witness held =>
    ⟨target, witness, ⟨MemoChain.source_interpretable ready, held.1.elim fun _ denotes =>
      denotes.trans (congrArg (Hom.comp _) (MemoChain.memChain_observe ys ready observeCached
        cachedI invariant start next observe))⟩, held.2⟩

@[trust_claim] theorem memAdaptiveCached_exhibit :
    (memAdaptiveCached ys ready observeCached cachedI invariant start next observe answer).exhibit =
      answer.exhibit := rfl

@[trust_claim] theorem memAdaptiveCached_ledger :
    (memAdaptiveCached ys ready observeCached cachedI invariant start next observe answer).ledger =
      answer.ledger := rfl

end RePPL.Ag.Templates
