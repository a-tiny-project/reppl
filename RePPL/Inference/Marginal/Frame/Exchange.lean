module

public import RePPL.Inference.Marginal.Frame

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding

variable {Γ Δ : Ctx}

def Frame.Same (b b' : Frame Δ Γ) : Prop :=
  ∀ safe : b.Defined, ∃ safe' : b'.Defined, ∀ residual,
    (b.drawn safe).entry residual = (b'.drawn safe').entry residual

theorem Frame.Same.refl (b : Frame Δ Γ) : b.Same b :=
  fun safe => ⟨safe, fun _ => rfl⟩

theorem Frame.Same.trans {b b' b'' : Frame Δ Γ} (first : b.Same b') (second : b'.Same b'') :
    b.Same b'' := fun safe => by
  obtain ⟨safe', entries⟩ := first safe
  obtain ⟨safe'', entries'⟩ := second safe'
  exact ⟨safe'', fun residual => (entries residual).trans (entries' residual)⟩

end RePPL.Inference.Marginal.Frame

namespace RePPL.Inference.Marginal.Frame.Exchange

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append

variable {Γ Γ' Γ₀ Δ Δ₀ : Ctx} {A B : Ty} {g g' h : Grade}

def _root_.RePPL.Inference.Marginal.Frame.Frame.Restates (sourceBase : Suffix Γ₀ Γ)
    (sourceBase' : Suffix Γ₀ Γ') (b : Frame Δ Γ) (M : Code Γ g A) (b₀ : Frame Δ Γ')
    (M₀ : Code Γ' g' A) : Prop :=
  ∀ safe : b.Defined, ∃ safe₀ : b₀.Defined,
    ∀ statementSafe : Safe M₀ Measure.Set.univ, ∃ sourceSafe : Safe M Measure.Set.univ,
      ∀ residual,
        SFinite.bind ((b.drawn safe).entry residual)
            (kept M sourceSafe (Space.productMap (Hom.identity (space A)) sourceBase.env)) =
          SFinite.bind ((b₀.drawn safe₀).entry residual)
            (kept M₀ statementSafe (Space.productMap (Hom.identity (space A)) sourceBase'.env))

theorem J.exchange {sourceBase : Suffix Γ₀ Γ} {sourceBase' : Suffix Γ₀ Γ'}
    {residualBase : Suffix Δ₀ Δ} {b : Frame Δ Γ} {b₀ : Frame Δ Γ'} {M : Code Γ g A}
    {M₀ : Code Γ' g' A} {R : Code Δ h B} {after : Frame (B :: Δ₀) (A :: Γ₀)}
    (restates : b.Restates sourceBase sourceBase' M b₀ M₀)
    (inner : J sourceBase' residualBase b₀ M₀ R after) : J sourceBase residualBase b M R after := by
  refine ⟨fun safe => ?_⟩
  obtain ⟨safe₀, laws⟩ := restates safe
  obtain ⟨safe', marg⟩ := inner.holds safe₀
  obtain ⟨sourceSafe, laws⟩ := laws marg.sourceSafe
  exact ⟨safe', sourceSafe, marg.residualSafe,
    fun residual holds => (laws residual).trans (marg.commutes residual holds), marg.keeps⟩

theorem J.convert {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ} {b b₀ : Frame Δ Γ}
    {M : Code Γ g A} {R : Code Δ h B} {after : Frame (B :: Δ₀) (A :: Γ₀)}
    (same : b.Same b₀) (inner : J sourceBase residualBase b₀ M R after) :
    J sourceBase residualBase b M R after := by
  refine Exchange.J.exchange (fun safe => ?_) inner
  obtain ⟨safe₀, entries⟩ := same safe
  exact ⟨safe₀, fun statementSafe => ⟨statementSafe, fun residual => by rw [entries residual]⟩⟩

theorem J.convert_exit {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ} {b : Frame Δ Γ}
    {M : Code Γ g A} {R : Code Δ h B} {after after' : Frame (B :: Δ₀) (A :: Γ₀)}
    (inner : J sourceBase residualBase b M R after) (same : after.Same after') :
    J sourceBase residualBase b M R after' := by
  refine ⟨fun safe => ?_⟩
  obtain ⟨afterSafe, marg⟩ := inner.holds safe
  obtain ⟨safe', entries⟩ := same afterSafe
  exact ⟨safe', marg.exit_congr fun point _ => (entries _).symm⟩

/-- A program followed by returning its result has the program's law. -/
theorem law_tail (M : Code Γ g A)
    (safe : Safe (Code.bind M (Code.ret (.var .head))) Measure.Set.univ)
    (sourceSafe : Safe M Measure.Set.univ) (input : (environment Γ).Carrier) :
    law (Code.bind M (Code.ret (.var .head))) safe input = law M sourceSafe input := by
  rw [law_bind M _ safe sourceSafe (Safe.ret (Safe.var _)) input]
  refine (SFinite.bind_congr rfl fun result => ?_).trans (SFinite.bind_unit _)
  show law (Code.ret (.var .head)) _ (result, input) = SFinite.pure _ result
  rw [law_ret _ _ (Safe.var _)]
  exact congrArg (SFinite.pure _) (Safe.Values.var_apply Var.head (Safe.var _) _)

/-- The right unit law as a restatement: at any frame, a program is restated
as the program followed by returning its result. -/
theorem restates_tail (sourceBase : Suffix Γ₀ Γ) (b : Frame Δ Γ) (M : Code Γ g A) :
    b.Restates sourceBase sourceBase M b (Code.bind M (Code.ret (.var .head))) := fun safe =>
  ⟨safe, fun statementSafe => ⟨Safe.bind_source statementSafe, fun residual =>
    SFinite.bind_congr rfl fun input => by
      rw [kept_apply, kept_apply, law_tail M statementSafe (Safe.bind_source statementSafe) input]⟩⟩

/-- **A statement in tail position.** A program that ends a block is judged as
the program followed by returning its result: `J.seq` after `restates_tail`.
The second premise judges that return at the frame the program leaves, so a
rule stated for a statement applies to the last one, and what closes a block
after a statement closes it here. -/
theorem J.tail {D : Ty} {h' : Grade} {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ}
    {b : Frame Δ Γ} {M : Code Γ g A} {R : Code Δ h B} {b₁ : Frame (B :: Δ) (A :: Γ)}
    {S : Code (B :: Δ) h' D} {b' : Frame (D :: Δ₀) (A :: Γ₀)}
    (first : J .refl .refl b M R b₁)
    (second : J (.cons sourceBase) (.cons residualBase) b₁ (Code.ret (.var .head)) S b') :
    J sourceBase residualBase b M (Code.bind R S) b' :=
  J.exchange (restates_tail sourceBase b M) (J.seq first second)

private theorem suffixTail_env : {Γ Γ' : Ctx} → (ending : Suffix (A :: Γ) Γ') →
    (point : (environment Γ').Carrier) → (suffixTail ending).env point = (ending.env point).2
  | _, _, .refl, _ => rfl
  | _, _, .cons ending, point => suffixTail_env ending point.2

private theorem reads_safe_head {L : Ctx} : {Γ : Ctx} → (reads : Reads Δ L (A :: Γ)) →
    reads.Defined → Safe reads.head Measure.Set.univ
  | _, .cons _ _, safe => safe.1
  | _, .same _, _ => Safe.var _

private theorem reads_safe_tail {L : Ctx} : {Γ : Ctx} → (reads : Reads Δ L (A :: Γ)) →
    reads.Defined → reads.tail.Defined
  | _, .cons _ _, safe => safe.2
  | _, .same _, _ => trivial

private theorem reads_safe_drop {L : Ctx} : {Γ : Ctx} → (ending : Suffix Γ₀ Γ) →
    (reads : Reads Δ L Γ) → reads.Defined → (reads.drop ending).Defined
  | _, .refl, _, safe => safe
  | _, .cons ending, reads, safe => reads_safe_drop ending reads.tail (reads_safe_tail reads safe)

private theorem reads_env_head {L : Ctx} : {Γ : Ctx} → (reads : Reads Δ L (A :: Γ)) →
    (safe : reads.Defined) → (headSafe : Safe reads.head Measure.Set.univ) →
    (latent : (environment L).Carrier) → (residual : (environment Δ).Carrier) →
    Safe.Meaning.meaning reads.head headSafe (joinOf (Γ₀ := Δ) L (latent, residual)) =
      (reads.env safe (latent, residual)).1
  | _, .cons _ _, _, _, _, _ => rfl
  | _, .same ending, _, _, latent, residual =>
      (Safe.Values.var_apply _ _ _).trans
        ((lookup_inBack L (ending.var .head) _).trans
          ((congrArg (Space.Types.lookup (ending.var .head)) (backOf_joinOf L latent residual)).trans
            (Suffix.lookup_env ending .head residual)))

private theorem reads_env_tail {L : Ctx} : {Γ : Ctx} → (reads : Reads Δ L (A :: Γ)) →
    (safe : reads.Defined) → (tailSafe : reads.tail.Defined) →
    (latent : (environment L).Carrier) → (residual : (environment Δ).Carrier) →
    reads.tail.env tailSafe (latent, residual) = (reads.env safe (latent, residual)).2
  | _, .cons _ _, _, _, _, _ => rfl
  | _, .same ending, _, _, _, residual => suffixTail_env ending residual

private theorem reads_env_drop {L : Ctx} : {Γ : Ctx} → (ending : Suffix Γ₀ Γ) →
    (reads : Reads Δ L Γ) → (safe : reads.Defined) → (dropped : (reads.drop ending).Defined) →
    (latent : (environment L).Carrier) → (residual : (environment Δ).Carrier) →
    (reads.drop ending).env dropped (latent, residual) = ending.env (reads.env safe (latent, residual))
  | _, .refl, _, _, _, _, _ => rfl
  | _, .cons ending, reads, safe, dropped, latent, residual =>
      (reads_env_drop ending reads.tail (reads_safe_tail reads safe) dropped latent residual).trans
        (congrArg ending.env (reads_env_tail reads safe (reads_safe_tail reads safe) latent residual))

/-- Restrict a judgment's retained source context to any suffix `sourceBase`,
dropping temporary source variables (such as a restated weight read) from the
exit frame. -/
theorem J.dropSource (sourceBase : Suffix Γ₀ Γ) {residualBase : Suffix Δ₀ Δ}
    {b : Frame Δ Γ} {M : Code Γ g A} {R : Code Δ h B}
    {b' : Frame (B :: Δ₀) (A :: Γ)}
    (inner : J .refl residualBase b M R b') :
    J sourceBase residualBase b M R
      ⟨b'.latents, b'.cells, .cons b'.reads.head (b'.reads.tail.drop sourceBase)⟩ := by
  refine ⟨fun safe => ?_⟩
  obtain ⟨safe', marg⟩ := inner.holds safe
  let dropped : Frame (B :: Δ₀) (A :: Γ₀) :=
    ⟨b'.latents, b'.cells, .cons b'.reads.head (b'.reads.tail.drop sourceBase)⟩
  have droppedSafe : dropped.Defined :=
    ⟨safe'.cells, reads_safe_head b'.reads safe'.reads,
      reads_safe_drop sourceBase b'.reads.tail (reads_safe_tail b'.reads safe'.reads)⟩
  refine ⟨droppedSafe, marg.sourceSafe, marg.residualSafe, fun residual holds => ?_, marg.keeps⟩
  let project : Hom (environment (A :: Γ)) (environment (A :: Γ₀)) :=
    Space.productMap (Hom.identity (space A)) sourceBase.env
  have comm := congrArg (SFinite.map project) (marg.commutes residual holds)
  have lhs :
      SFinite.map project
          (SFinite.bind ((b.drawn safe).entry residual)
            (kept M marg.sourceSafe (Space.productMap (Hom.identity (space A)) Suffix.refl.env))) =
        SFinite.bind ((b.drawn safe).entry residual) (kept M marg.sourceSafe project) := by
    show SFinite.bind (SFinite.bind _ _) _ = _
    rw [SFinite.bind_assoc]
    refine SFinite.bind_congr rfl fun input => ?_
    show SFinite.bind (kept M marg.sourceSafe _ input) _ = kept M marg.sourceSafe project input
    rw [kept_apply, kept_apply, SFinite.bind_assoc]
    refine SFinite.bind_congr rfl fun result => ?_
    show SFinite.bind (SFinite.pure _ _) _ = _
    rw [SFinite.pure_bind]
    rfl
  have rhs :
      SFinite.map project
          (SFinite.bind (keepAll R marg.residualSafe residual)
            (Hom.comp (b'.drawn safe').entry (Space.productMap (Hom.identity (space B)) residualBase.env))) =
        SFinite.bind (keepAll R marg.residualSafe residual)
          (Hom.comp (dropped.drawn droppedSafe).entry
            (Space.productMap (Hom.identity (space B)) residualBase.env)) := by
    show SFinite.bind (SFinite.bind _ _) _ = _
    rw [SFinite.bind_assoc]
    refine SFinite.bind_congr rfl fun point => ?_
    refine (Drawn.entry_map (b'.drawn safe') (dropped.drawn droppedSafe) (Hom.identity _) project
      (Space.productMap (Hom.identity (space B)) residualBase.env point)
      (Space.productMap (Hom.identity (space B)) residualBase.env point)
      (SFinite.bind_unit _).symm fun latent => ?_).symm
    exact Prod.ext
      (reads_env_head b'.reads safe'.reads droppedSafe.reads.1 latent _)
      ((reads_env_drop sourceBase b'.reads.tail (reads_safe_tail b'.reads safe'.reads)
          droppedSafe.reads.2 latent _).trans
        (congrArg sourceBase.env
          (reads_env_tail b'.reads safe'.reads (reads_safe_tail b'.reads safe'.reads) latent _)))
  exact lhs.symm.trans (comm.trans rhs)

end RePPL.Inference.Marginal.Frame.Exchange
