module

public import RePPL.Ch.Meaning.Rewrite
public import RePPL.Inference.Weighted.Law
public import RePPL.Inference.Core.Decompose.Registry
meta import Trust.Claim
public meta import RePPL.Inference.Core.Decompose.Registry
meta import RePPL.Meta.Kernel

@[expose] public section

/-!
# Balanced associativity for deep unused-binder chains

Long sequential chains of `Code.bind` whose intermediate binders are unused
form right-associated syntax trees of linear depth, which exceed Lean's
default recursion limit during declaration processing and exhibit delivery.
This module proves semantic equivalence between such right-associated chains
and height-balanced binary trees, and registers an exploit candidate provider
that transforms chains of length 32 or more in bounded proof depth.
-/

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Balance

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Safe.Meaning Space.Monad Space.Types

noncomputable def drop1 {ctx : Ctx} {bound : Ty} :
    Hom (environment (bound :: ctx)) (environment ctx) :=
  Space.second (space bound) (environment ctx)

noncomputable def drop2 {ctx : Ctx} {b0 b1 : Ty} :
    Hom (environment (b1 :: b0 :: ctx)) (environment ctx) :=
  Hom.comp (drop1 (ctx := ctx) (bound := b0)) (drop1 (ctx := b0 :: ctx) (bound := b1))

noncomputable def drop4 {ctx : Ctx} {b0 b1 b2 b3 : Ty} :
    Hom (environment (b3 :: b2 :: b1 :: b0 :: ctx)) (environment ctx) :=
  Hom.comp (drop2 (ctx := ctx) (b0 := b0) (b1 := b1))
    (drop2 (ctx := b1 :: b0 :: ctx) (b0 := b2) (b1 := b3))

noncomputable def drop8 {ctx : Ctx} {b0 b1 b2 b3 b4 b5 b6 b7 : Ty} :
    Hom (environment (b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: ctx)) (environment ctx) :=
  Hom.comp (drop4 (ctx := ctx) (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3))
    (drop4 (ctx := b3 :: b2 :: b1 :: b0 :: ctx) (b0 := b4) (b1 := b5) (b2 := b6) (b3 := b7))

noncomputable def drop16 {ctx : Ctx}
    {b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Ty} :
    Hom (environment (b15 :: b14 :: b13 :: b12 :: b11 :: b10 :: b9 :: b8 ::
      b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: ctx)) (environment ctx) :=
  Hom.comp
    (drop8 (ctx := ctx) (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3)
      (b4 := b4) (b5 := b5) (b6 := b6) (b7 := b7))
    (drop8 (ctx := b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: ctx)
      (b0 := b8) (b1 := b9) (b2 := b10) (b3 := b11)
      (b4 := b12) (b5 := b13) (b6 := b14) (b7 := b15))

def emptyRenaming {ctx : Ctx} : Renaming [] ctx
  | _, v => nomatch v

def consRenaming {head : Ty} {tail target : Ctx}
    (atHead : Var target head) (atTail : Renaming tail target) :
    Renaming (head :: tail) target
  | _, .head => atHead
  | _, .tail v => atTail v

@[trust_claim] theorem agree_empty {ctx : Ctx}
    (drop : Hom (environment ctx) (environment [])) :
    ∀ {ty : Ty} (v : Var [] ty) (e : (environment ctx).Carrier),
      (lookup (emptyRenaming v)).apply e = (lookup v).apply (drop.apply e)
  | _, v, _ => nomatch v

@[trust_claim] theorem agree_cons {head : Ty} {tail ctx : Ctx}
    (atHead : Var ctx head) (atTail : Renaming tail ctx)
    (dropHead : Hom (environment ctx) (environment (head :: tail)))
    (hHead : ∀ e, (lookup atHead).apply e =
      (lookup (Var.head (context := tail) (ty := head))).apply (dropHead.apply e))
    (hTail : ∀ {ty : Ty} (v : Var tail ty) (e : (environment ctx).Carrier),
      (lookup (atTail v)).apply e = (lookup v).apply ((Hom.comp drop1 dropHead).apply e)) :
    ∀ {ty : Ty} (v : Var (head :: tail) ty) (e : (environment ctx).Carrier),
      (lookup (consRenaming atHead atTail v)).apply e = (lookup v).apply (dropHead.apply e)
  | _, .head, e => hHead e
  | _, .tail v, e => hTail v e

@[trust_claim] theorem lookup_base {ctx0 : Ctx} {ty : Ty} (v0 : Var ctx0 ty)
    (e : (environment ctx0).Carrier) :
    (lookup v0).apply e = (lookup v0).apply ((Hom.identity (environment ctx0)).apply e) := rfl

@[trust_claim] theorem lookup_tail_cast {ctx ctx0 : Ctx} {bound ty : Ty}
    (v : Var ctx ty) (v0 : Var ctx0 ty)
    {dropOld : Hom (environment ctx) (environment ctx0)}
    {dropNew : Hom (environment (bound :: ctx)) (environment ctx0)}
    (same : ∀ e, dropNew.apply e = dropOld.apply e.2)
    (prev : ∀ e, (lookup v).apply e = (lookup v0).apply (dropOld.apply e))
    (e : (environment (bound :: ctx)).Carrier) :
    (lookup (.tail v)).apply e = (lookup v0).apply (dropNew.apply e) :=
  (prev e.2).trans (congrArg (lookup v0).apply (same e).symm)

@[trust_claim] theorem lookup_tail_comp1 {ctx ctx0 : Ctx} {bound ty : Ty}
    (v : Var ctx ty) (v0 : Var ctx0 ty)
    (dropOld : Hom (environment ctx) (environment ctx0))
    (prev : ∀ e, (lookup v).apply e = (lookup v0).apply (dropOld.apply e))
    (e : (environment (bound :: ctx)).Carrier) :
    (lookup (.tail v)).apply e =
      (lookup v0).apply ((Hom.comp dropOld (drop1 (ctx := ctx) (bound := bound))).apply e) :=
  prev e.2

@[trust_claim] theorem lookup_tail_comp16 {ctx ctx0 : Ctx}
    {b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 ty : Ty}
    (v : Var ctx ty) (v0 : Var ctx0 ty)
    (d : Hom (environment ctx) (environment ctx0))
    (prev : ∀ e, (lookup v).apply e = (lookup v0).apply (d.apply e))
    (e : (environment (b15 :: b14 :: b13 :: b12 :: b11 :: b10 :: b9 :: b8 ::
      b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: ctx)).Carrier) :
    (lookup (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail
      (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail v))))))))))))))))).apply e =
      (lookup v0).apply ((Hom.comp d (drop16 (ctx := ctx))).apply e) :=
  prev e.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

@[trust_claim] theorem hDrop_comp1 {ctx ctx0 : Ctx} {bound : Ty}
    (d : Hom (environment ctx) (environment ctx0))
    (e : (environment (bound :: ctx)).Carrier) :
    (Hom.comp d (drop1 (ctx := ctx) (bound := bound))).apply e = d.apply e.2 := rfl

@[trust_claim] theorem hDrop_comp16 {ctx ctx0 : Ctx}
    {b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Ty}
    (d : Hom (environment ctx) (environment ctx0))
    (e : (environment (b15 :: b14 :: b13 :: b12 :: b11 :: b10 :: b9 :: b8 ::
      b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: ctx)).Carrier) :
    (Hom.comp d (drop16 (ctx := ctx)
        (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3)
        (b4 := b4) (b5 := b5) (b6 := b6) (b7 := b7)
        (b8 := b8) (b9 := b9) (b10 := b10) (b11 := b11)
        (b12 := b12) (b13 := b13) (b14 := b14) (b15 := b15))).apply e =
      (Hom.comp (Hom.comp (Hom.comp (Hom.comp (Hom.comp (Hom.comp (Hom.comp (Hom.comp
        (Hom.comp (Hom.comp (Hom.comp (Hom.comp (Hom.comp (Hom.comp (Hom.comp d
          (drop1 (ctx := ctx) (bound := b0)))
          (drop1 (ctx := b0 :: ctx) (bound := b1)))
          (drop1 (ctx := b1 :: b0 :: ctx) (bound := b2)))
          (drop1 (ctx := b2 :: b1 :: b0 :: ctx) (bound := b3)))
          (drop1 (ctx := b3 :: b2 :: b1 :: b0 :: ctx) (bound := b4)))
          (drop1 (ctx := b4 :: b3 :: b2 :: b1 :: b0 :: ctx) (bound := b5)))
          (drop1 (ctx := b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: ctx) (bound := b6)))
          (drop1 (ctx := b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: ctx) (bound := b7)))
          (drop1 (ctx := b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: ctx) (bound := b8)))
          (drop1 (ctx := b8 :: b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: ctx) (bound := b9)))
          (drop1 (ctx := b9 :: b8 :: b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: ctx) (bound := b10)))
          (drop1 (ctx := b10 :: b9 :: b8 :: b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: ctx) (bound := b11)))
          (drop1 (ctx := b11 :: b10 :: b9 :: b8 :: b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: ctx) (bound := b12)))
          (drop1 (ctx := b12 :: b11 :: b10 :: b9 :: b8 :: b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: ctx) (bound := b13)))
          (drop1 (ctx := b13 :: b12 :: b11 :: b10 :: b9 :: b8 :: b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: ctx) (bound := b14))).apply e.2 := rfl

@[trust_claim] theorem step_safe_of_rename {ctx0 ctx : Ctx} {g : Grade} {ty : Ty}
    {s' : Code ctx0 g ty} {s : Code ctx g ty}
    (r : Renaming ctx0 ctx) (same : s'.rename r = s)
    (s'Safe : Safe s' Probability.Measure.Set.univ) :
    Safe s Probability.Measure.Set.univ :=
  same ▸ Safe.rename s' r s'Safe

@[trust_claim] theorem step_meaning_of_rename {ctx0 ctx : Ctx} {g : Grade} {ty : Ty}
    {s' : Code ctx0 g ty} {s : Code ctx g ty}
    (r : Renaming ctx0 ctx) (same : s'.rename r = s)
    (s'Safe : Safe s' Probability.Measure.Set.univ)
    (sSafe : Safe s Probability.Measure.Set.univ)
    (drop : Hom (environment ctx) (environment ctx0))
    (agree : ∀ {t : Ty} (v : Var ctx0 t) (e : (environment ctx).Carrier),
      lookup (r v) e = lookup v (drop e))
    (e : (environment ctx).Carrier) :
    Laws.embed g (space ty) (meaning s sSafe e) =
      Laws.embed g (space ty) (meaning s' s'Safe (drop e)) := by
  subst same
  exact congrArg (Laws.embed g (space ty)).toFun
    (rename_at s' s'Safe r sSafe e (drop e) (fun v => agree v e))

@[trust_claim] theorem bind_step_safe {ctx : Ctx} {gs gSuf : Grade} {bs res : Ty}
    {s : Code ctx gs bs} {suf : Code (bs :: ctx) gSuf res}
    (sSafe : Safe s Probability.Measure.Set.univ)
    (sufSafe : Safe suf Probability.Measure.Set.univ) :
    Safe (Code.bind s suf) Probability.Measure.Set.univ :=
  Safe.bind sSafe sufSafe

@[trust_claim] theorem bind_step_meaning {ctxk ctx0 : Ctx} {gs gs' gSuf gSuf' : Grade}
    {bs res : Ty}
    {s : Code ctxk gs bs} {suf : Code (bs :: ctxk) gSuf res}
    {s' : Code ctx0 gs' bs} {suf' : Code ctx0 gSuf' res}
    (sSafe : Safe s Probability.Measure.Set.univ)
    (sufSafe : Safe suf Probability.Measure.Set.univ)
    (s'Safe : Safe s' Probability.Measure.Set.univ)
    (suf'Safe : Safe suf' Probability.Measure.Set.univ)
    (dropk : Hom (environment ctxk) (environment ctx0))
    (dropk1 : Hom (environment (bs :: ctxk)) (environment ctx0))
    (hDrop : ∀ e, dropk1 e = dropk e.2)
    (hs : ∀ e,
      Laws.embed gs (space bs) (meaning s sSafe e) =
        Laws.embed gs' (space bs) (meaning s' s'Safe (dropk e)))
    (hsuf : ∀ e1,
      Laws.embed gSuf (space res) (meaning suf sufSafe e1) =
        Laws.embed gSuf' (space res) (meaning suf' suf'Safe (dropk1 e1)))
    (e : (environment ctxk).Carrier) :
    Laws.embed (Grade.join gs gSuf) (space res)
        (meaning (Code.bind s suf) (Safe.bind sSafe sufSafe) e) =
      Laws.embed (Grade.join gs' gSuf') (space res)
        (meaning (Code.bind s' (suf'.weaken bs))
          (Safe.bind s'Safe (Safe.rename suf' (Renaming.weaken bs) suf'Safe)) (dropk e)) := by
  have sufWeakSafe : Safe (suf'.weaken bs) Probability.Measure.Set.univ :=
    Safe.rename suf' (Renaming.weaken bs) suf'Safe
  rw [bind_embed_everywhere s suf _ sSafe sufSafe e,
    bind_embed_everywhere s' (suf'.weaken bs) _ s'Safe sufWeakSafe (dropk e)]
  refine SFinite.bind_congr (hs e) fun v => ?_
  exact (hsuf (v, e)).trans (by
    rw [hDrop (v, e)]
    exact congrArg (Laws.embed gSuf' (space res)).toFun
      (Safe.Meaning.weaken suf' suf'Safe _ v (dropk e)).symm)

@[trust_claim] theorem bind_unused_assoc_meaning {ctx : Ctx} {α β res : Ty}
    {gl gr gk : Grade}
    (l : Code ctx gl α) (r : Code ctx gr β) (k : Code ctx gk res)
    (lSafe : Safe l Probability.Measure.Set.univ)
    (rSafe : Safe r Probability.Measure.Set.univ)
    (kSafe : Safe k Probability.Measure.Set.univ)
    (e : (environment ctx).Carrier) :
    Laws.embed (Grade.join gl (Grade.join gr gk)) (space res)
        (meaning (Code.bind l ((Code.bind r (k.weaken β)).weaken α))
          (Safe.bind lSafe (Safe.rename _ (Renaming.weaken α)
            (Safe.bind rSafe (Safe.rename k (Renaming.weaken β) kSafe))))
          e) =
      Laws.embed (Grade.join (Grade.join gl gr) gk) (space res)
        (meaning (Code.bind (Code.bind l (r.weaken α)) (k.weaken β))
          (Safe.bind (Safe.bind lSafe (Safe.rename r (Renaming.weaken α) rSafe))
            (Safe.rename k (Renaming.weaken β) kSafe))
          e) := by
  have krSafe : Safe (k.weaken β) Probability.Measure.Set.univ :=
    Safe.rename k (Renaming.weaken β) kSafe
  have rSafe' : Safe (r.weaken α) Probability.Measure.Set.univ :=
    Safe.rename r (Renaming.weaken α) rSafe
  have brSafe : Safe (Code.bind r (k.weaken β)) Probability.Measure.Set.univ :=
    Safe.bind rSafe krSafe
  rw [bind_embed_everywhere l ((Code.bind r (k.weaken β)).weaken α) _ lSafe _ e,
    bind_embed_everywhere (Code.bind l (r.weaken α)) (k.weaken β) _ (Safe.bind lSafe rSafe') krSafe e,
    bind_embed_everywhere l (r.weaken α) _ lSafe rSafe' e,
    SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun va => ?_
  change Laws.embed (Grade.join gr gk) (space res)
      (meaning ((Code.bind r (k.weaken β)).weaken α) (Safe.rename _ (Renaming.weaken α) brSafe) (va, e)) =
    SFinite.bind (Laws.embed gr (space β) (meaning (r.weaken α) rSafe' (va, e)))
      (Hom.comp (Laws.embed gk (space res))
        (Hom.comp (meaning (k.weaken β) krSafe)
          (Space.pair (Hom.identity (space β)) (Hom.constant (space β) (environment ctx) e))))
  rw [Safe.Meaning.weaken (Code.bind r (k.weaken β)) brSafe _ va e,
    bind_embed_everywhere r (k.weaken β) _ rSafe krSafe e,
    Safe.Meaning.weaken r rSafe _ va e]

@[trust_claim] theorem bind_right_meaning_congr {ctx : Ctx} {α res : Ty}
    {gl gr1 gr2 : Grade}
    {l : Code ctx gl α} {k1 : Code ctx gr1 res} {k2 : Code ctx gr2 res}
    (lSafe : Safe l Probability.Measure.Set.univ)
    (k1Safe : Safe k1 Probability.Measure.Set.univ)
    (k2Safe : Safe k2 Probability.Measure.Set.univ)
    (same : ∀ e, Laws.embed gr1 (space res) (meaning k1 k1Safe e) =
      Laws.embed gr2 (space res) (meaning k2 k2Safe e))
    (e : (environment ctx).Carrier) :
    Laws.embed (Grade.join gl gr1) (space res)
        (meaning (Code.bind l (k1.weaken α)) (Safe.bind lSafe (Safe.rename k1 (Renaming.weaken α) k1Safe)) e) =
      Laws.embed (Grade.join gl gr2) (space res)
        (meaning (Code.bind l (k2.weaken α)) (Safe.bind lSafe (Safe.rename k2 (Renaming.weaken α) k2Safe)) e) := by
  have k1WeakSafe : Safe (k1.weaken α) Probability.Measure.Set.univ :=
    Safe.rename k1 (Renaming.weaken α) k1Safe
  have k2WeakSafe : Safe (k2.weaken α) Probability.Measure.Set.univ :=
    Safe.rename k2 (Renaming.weaken α) k2Safe
  rw [bind_embed_everywhere l (k1.weaken α) _ lSafe k1WeakSafe e,
    bind_embed_everywhere l (k2.weaken α) _ lSafe k2WeakSafe e]
  refine SFinite.bind_congr rfl fun va => ?_
  change Laws.embed gr1 (space res) (meaning (k1.weaken α) k1WeakSafe (va, e)) =
    Laws.embed gr2 (space res) (meaning (k2.weaken α) k2WeakSafe (va, e))
  rw [Safe.Meaning.weaken k1 k1Safe _ va e, Safe.Meaning.weaken k2 k2Safe _ va e]
  exact same e

@[trust_claim] theorem lawRefines_of_embed_eq {ctx : Ctx} {g : Grade} {res : Ty}
    {p q : Code ctx g res}
    (pSafe : Safe p Probability.Measure.Set.univ)
    (qSafe : Safe q Probability.Measure.Set.univ)
    (same : ∀ e, Laws.embed g (space res) (meaning p pSafe e) =
      Laws.embed g (space res) (meaning q qSafe e)) :
    Rewrite.LawRefines p q :=
  Rewrite.LawRefines.of_meaning_eq pSafe qSafe
    (Hom.ext fun e => (Space.Monad.Laws.embed_injective g (space res) (same e)).symm)

@[trust_claim] theorem valSafeOfPure {context : Ctx} {ty : Ty}
    (value : Val context ty) (pure : Pure value) (region : Safe.Region context) :
    Safe value region :=
  Safe.of_pure pure region

@[trust_claim] theorem answerSafe {Γ : Ctx} {g : Grade} {τ : Ty}
    {req : Core.Request (Core.Law.LawFamily (environment Γ) (space τ))}
    {p : Code Γ g τ} (answer : Core.Law.LawAnswer req p) :
    Safe p Probability.Measure.Set.univ := by
  obtain ⟨_, _, ⟨safe, _⟩, _, _⟩ := answer.holds
  exact safe

@[macro_inline, trust_claim] def weakenWeightedAnswer
    {context : Ctx} {X : Core.Law.QSpace} {encode : Hom X (environment context)}
    {grade : Grade} {first result : Ty} {program : Code context grade result}
    (answer : Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode result) program) :
    Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (Weighted.Law.extendEncoding first encode) result)
      (program.weaken first) :=
  Weighted.Law.renameAt (Renaming.weaken first)
    (Weighted.Law.reencode answer (Weighted.Law.weakenEncoding_covers first encode))

/-- Combine two independent weighted samplers whose continuation ignores the
first step's bound value, keeping balanced AST depth. -/
@[macro_inline, trust_claim] def balanceWeighted
    {context : Ctx} {X : Core.Law.QSpace} {encode : Hom X (environment context)}
    {leftGrade rightGrade : Grade} {first result : Ty}
    {left : Code context leftGrade first} {right : Code context rightGrade result}
    (leftAnswer : Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode first) left)
    (rightAnswer : Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode result) right) :
    Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode result)
      (Code.bind left (right.weaken first)) :=
  Weighted.Law.bindAt leftAnswer (weakenWeightedAnswer rightAnswer)

@[macro_inline, trust_claim] def balanceScoreAnswer
    {context : Ctx} {X : Core.Law.QSpace} (encode : Hom X (environment context))
    (weight : Val context (.real .nonneg)) (pure : Pure weight) :
    Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode .unit) (.score weight) :=
  Weighted.Law.scoreAt (Safe.of_pure (phrase := weight) pure Probability.Measure.Set.univ)

/-- Transport a weighted sampler answer across a `LawRefines` equivalence. -/
@[macro_inline, trust_claim] def balanceRefinesAnswer
    {context : Ctx} {X : Core.Law.QSpace} {encode : Hom X (environment context)}
    {grade : Grade} {result : Ty} {program rewritten : Code context grade result}
    (refines : Rewrite.LawRefines program rewritten)
    (safe : Safe program Probability.Measure.Set.univ)
    (answer : Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode result) rewritten) :
    Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode result) program :=
  Core.Answer.ofLawRefines refines safe answer

end RePPL.Inference.Weighted.Balance
