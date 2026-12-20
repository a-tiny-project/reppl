module

public import RePPL.Inference.Marginal.Frame.Script
public import RePPL.Inference.Marginal.Frame.Case
public import RePPL.Inference.Marginal.Frame.Select

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.State

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Inference.Marginal
open RePPL.Inference.Marginal.Frame
open RePPL.Ch.Syntax.Binding.Append
open RePPL.Inference.Marginal.Frame.Close
open RePPL.Inference.Marginal.Frame.Loop RePPL.Inference.Marginal.Frame.Leaves
open RePPL.Inference.Marginal.Frame.Tactic RePPL.Inference.Marginal.Frame.Script

variable {Γ Γ₀ Δ Δ₀ Δ' Θ L : Ctx} {A B E S T : Ty} {g h : Grade}

/-- The frame a loop keeps when its state is a residual value: the entry
frame's cells with their places read from the packed state, and the source
state read from the pack's last component. -/
def _root_.RePPL.Inference.Marginal.Frame.Frame.state (b : Frame Δ Γ) (S : Ty) :
    Frame (b.cells.packTy S :: Δ) (S :: Γ) :=
  ⟨b.latents, b.cells.unpack (.var .head),
    .cons ((b.cells.last (.var .head)).rename (inBack b.latents)) (b.reads.weaken _)⟩

theorem Cells.last_subst {σ : Substitution Δ' Θ} : {L : Ctx} → (cells : Cells Δ L) → {T : Ty} →
    (packed : Val Δ' (cells.packTy T)) → (cells.last packed).subst σ = cells.last (packed.subst σ)
  | _, .nil, _, _ => rfl
  | _, .cons _ rest, _, packed => last_subst rest (.projectSecond packed)

theorem Cells.last_cancel : {L : Ctx} → (cells : Cells Δ L) → {T : Ty} → (last : Val Δ T) →
    (rename : Renaming Δ Θ) → (packed : Val Θ (cells.packTy T)) →
    cancel packed = cancel ((cells.pack last).rename rename) →
    cancel (cells.last packed) = cancel (last.rename rename)
  | _, .nil, _, _, _, _, same => same
  | _, .cons _ rest, _, last, rename, packed, same =>
      last_cancel rest last rename (.projectSecond packed) (congrArg takeSecond same)

theorem Cells.unpack_weaken {σ : Substitution Δ' (B :: Δ)} : {L : Ctx} → (cells : Cells Δ L) → {T : Ty} →
    (last : Val Δ T) → (packed : Val Δ' (cells.packTy T)) →
    cancel (packed.subst σ) = cancel ((cells.pack last).weaken B) →
    Cells.Through σ (cells.unpack packed) (cells.weaken B)
  | _, .nil, _, _, _, _ => .nil
  | _, .cons ⟨_, _, _, _, _⟩ rest, _, last, packed, same =>
      .cons (Through.reduce (congrArg takeFirst same))
        (unpack_weaken rest last (.projectSecond packed) (congrArg takeSecond same))

theorem state_read {residualBase : Suffix Δ₀ Δ} (b : Frame Δ Γ) {value : Val Γ A} {value' : Val Δ A}
    (reads : b.translate value = some value') :
    Through (closing (Thin.id _) ((b.cells.pack value').weaken .unit) residualBase)
      ((b.cells.last (.var .head)).rename (inBack b.latents))
      ((value.subst b.reads.subst).rename (underFront (Renaming.weaken .unit) b.latents)) := by
  have renamed : value'.rename (inBack b.latents) = value.subst b.reads.subst :=
    b.rename_translate reads
  have packed : (Phrase.var Var.head : Val (b.cells.packTy A :: Δ₀) (b.cells.packTy A)).subst
      (Substitution.preRename (inBack b.latents)
        (closing (Thin.id _) ((b.cells.pack value').weaken .unit) residualBase)) =
      (b.cells.pack value').rename (Renaming.comp (Renaming.weaken .unit) (inBack b.latents)) := by
    show closing _ _ _ (inBack b.latents .head) = _
    unfold closing
    rw [splitVar_inBack]
    exact Phrase.rename_comp _ _ _
  have same : @Eq (Renaming Δ (b.latents ++ .unit :: Δ))
      (Renaming.comp (Renaming.weaken .unit) (inBack b.latents))
      (Renaming.comp (inBack b.latents) (underFront (Renaming.weaken .unit) b.latents)) := by
    funext ty boundVar
    exact (underFront_inBack (Renaming.weaken .unit) b.latents boundVar).symm
  refine Through.reduce ?_
  rw [Phrase.subst_rename, Cells.last_subst, packed, ← renamed, Phrase.rename_comp, ← same]
  exact Cells.last_cancel b.cells value' _ _ rfl

def suffixWeaken (residualBase : Suffix Δ₀ Δ) : Renaming Δ₀ (.unit :: Δ) :=
  fun boundVar => .tail (residualBase.var boundVar)

theorem underFrontPartial_dropHead_inverse : (L : Ctx) → {B : Ty} → {Δ₀ : Ctx} →
    {ty : Ty} → (boundVar : Var (L ++ B :: Δ₀) ty) → (image : Var (L ++ Δ₀) ty) →
    underFrontPartial (dropHead (V := B)) L boundVar = some image →
    underFront (Renaming.weaken B) L image = boundVar
  | [], _, _, _, .head, _, found => by cases found
  | [], _, _, _, .tail _, _, found => by cases found; rfl
  | _ :: _, _, _, _, .head, _, found => by cases found; rfl
  | _ :: L, B, _, _, .tail boundVar, image, found => by
      cases h : underFrontPartial (dropHead (V := B)) L boundVar with
      | none => simp [underFrontPartial, h] at found
      | some inner =>
          simp [underFrontPartial, h] at found
          cases found
          exact congrArg Var.tail (underFrontPartial_dropHead_inverse L boundVar inner h)

theorem closing_weaken_subst {L Δ₀ Δ : Ctx} {B T : Ty}
    (pack : Val (.unit :: Δ) B) (residualBase : Suffix Δ₀ Δ)
    (v : Val (L ++ Δ₀) T) :
    (v.rename (underFront (Renaming.weaken B) L)).subst (closing (Thin.id L) pack residualBase) =
      v.rename (underFront (suffixWeaken residualBase) L) := by
  rw [Phrase.subst_rename]
  have same : @Eq (Substitution (L ++ Δ₀) (L ++ .unit :: Δ))
      (Substitution.preRename (underFront (Renaming.weaken B) L)
        (closing (Thin.id L) pack residualBase))
      (Substitution.ofRenaming (underFront (suffixWeaken residualBase) L)) := by
    funext ty boundVar
    rcases splitVar_spec L boundVar with ⟨latent, _, rfl⟩ | ⟨residual, _, rfl⟩
    · simp only [Substitution.preRename, Substitution.ofRenaming, underFront_inFront,
        closing, splitVar_inFront, Sum.elim_inl, Thin.var_id]
    · simp only [Substitution.preRename, Substitution.ofRenaming, underFront_inBack,
        closing, closingResidual, splitVar_inBack, Sum.elim_inr, Renaming.weaken,
        suffixWeaken]
      rfl
  rw [same, Phrase.subst_ofRenaming]

theorem through_dropPack {L Δ₀ Δ : Ctx} {B T : Ty}
    {pack : Val (.unit :: Δ) B} {residualBase : Suffix Δ₀ Δ}
    {a : Val (L ++ B :: Δ₀) T} {w : Val (L ++ .unit :: Δ) T}
    (dropped : (PartialRenaming.renameOption a (underFrontPartial (dropHead (V := B)) L)).map
        (fun a₀ => cancel (a₀.rename (underFront (suffixWeaken residualBase) L))) =
      some (cancel w)) :
    Through (closing (Thin.id L) pack residualBase) a w := by
  cases h : PartialRenaming.renameOption a (underFrontPartial (dropHead (V := B)) L) with
  | none => rw [h] at dropped; cases dropped
  | some a₀ =>
      rw [h] at dropped
      injection dropped with same
      have eqA := PartialRenaming.rename_of_renameOption a (underFrontPartial (dropHead (V := B)) L)
        (underFront (Renaming.weaken B) L) (underFrontPartial_dropHead_inverse L) h
      refine Through.reduce ?_
      rw [← eqA, closing_weaken_subst]
      exact same

theorem takeFirst_rename {Γ Δ : Ctx} {S T : Ty} (pair : Val Γ (.product S T)) (ρ : Renaming Γ Δ) :
    takeFirst (pair.rename ρ) = (takeFirst pair).rename ρ := by
  cases pair <;> rfl

theorem takeSecond_rename {Γ Δ : Ctx} {S T : Ty} (pair : Val Γ (.product S T)) (ρ : Renaming Γ Δ) :
    takeSecond (pair.rename ρ) = (takeSecond pair).rename ρ := by
  cases pair <;> rfl

theorem cancel_rename {Γ Δ : Ctx} {judgment : Judgment}
    (phrase : Phrase Γ judgment) (ρ : Renaming Γ Δ) :
    cancel (phrase.rename ρ) = (cancel phrase).rename ρ := by
  induction phrase with
  | pair first second ih₁ ih₂ =>
      show Phrase.pair (cancel (first.rename ρ)) (cancel (second.rename ρ)) =
        Phrase.pair ((cancel first).rename ρ) ((cancel second).rename ρ)
      rw [ih₁, ih₂]
  | projectFirst pair ih =>
      show takeFirst (cancel (pair.rename ρ)) = (takeFirst (cancel pair)).rename ρ
      rw [ih, takeFirst_rename]
  | projectSecond pair ih =>
      show takeSecond (cancel (pair.rename ρ)) = (takeSecond (cancel pair)).rename ρ
      rw [ih, takeSecond_rename]
  | unary op operand ih =>
      show Phrase.unary op (cancel (operand.rename ρ)) = Phrase.unary op ((cancel operand).rename ρ)
      rw [ih]
  | binary op left right ih₁ ih₂ =>
      show Phrase.binary op (cancel (left.rename ρ)) (cancel (right.rename ρ)) =
        Phrase.binary op ((cancel left).rename ρ) ((cancel right).rename ρ)
      rw [ih₁, ih₂]
  | _ => rfl

theorem reads_vals_weaken_get {L Δ : Ctx} (B : Ty) :
    {Γ : Ctx} → (reads : Reads Δ L Γ) → {ty : Ty} → (boundVar : Var Γ ty) →
    (Reads.vals Γ (reads.weaken B)).get boundVar =
      ((Reads.vals Γ reads).get boundVar).rename (underFront (Renaming.weaken B) L)
  | _ :: _, .cons _ _, _, .head => rfl
  | _ :: _, .cons _ rest, _, .tail boundVar => reads_vals_weaken_get B rest boundVar
  | _ :: _, .same ending, _, .head => by
      show Phrase.var (inBack L (.tail (ending.var .head))) =
        Phrase.var (underFront (Renaming.weaken B) L (inBack L (ending.var .head)))
      rw [underFront_inBack]
      rfl
  | _ :: _, .same ending, _, .tail boundVar =>
      reads_vals_weaken_get B (.same (suffixTail ending)) boundVar

theorem assignmentDrop_reads_vals {L Δ : Ctx} :
    {Γ₀ Γ : Ctx} → (reads : Reads Δ L Γ) → (sourceBase : Suffix Γ₀ Γ) →
    assignmentDrop (Reads.vals Γ reads) sourceBase = Reads.vals Γ₀ (reads.drop sourceBase)
  | _, _, _, .refl => rfl
  | _, _ :: _, reads, .cons ending => assignmentDrop_reads_vals reads.tail ending

theorem reads_drop_weaken {L Δ : Ctx} (B : Ty) :
    {Γ₀ Γ : Ctx} → (reads : Reads Δ L Γ) → (sourceBase : Suffix Γ₀ Γ) →
    (reads.weaken B).drop sourceBase = (reads.drop sourceBase).weaken B
  | _, _, _, .refl => rfl
  | _, _ :: _, .cons _ rest, .cons ending => reads_drop_weaken B rest ending
  | _, _ :: _, .same ending, .cons sourceBase => reads_drop_weaken B (.same (suffixTail ending)) sourceBase

def shiftCancelReads (residualBase : Suffix Δ₀ Δ) : {Γ : Ctx} → Reads Δ₀ L Γ → Reads Δ L Γ
  | [], _ => .nil
  | _ :: _, r => .cons (cancel (r.head.rename (underFront (fun boundVar => residualBase.var boundVar) L)))
      (shiftCancelReads residualBase r.tail)

def cancelAllReads : {Γ : Ctx} → Reads Δ L Γ → Reads Δ L Γ
  | [], _ => .nil
  | _ :: _, r => .cons (cancel r.head) (cancelAllReads r.tail)

theorem reads_shiftCancel_eq_cancelAll {L Δ₀ Δ : Ctx} {residualBase : Suffix Δ₀ Δ} :
    {Γ : Ctx} → {r₁ : Reads Δ₀ L Γ} → {r₂ : Reads Δ L Γ} →
    shiftCancelReads residualBase r₁ = cancelAllReads r₂ →
    ∀ {ty : Ty} (boundVar : Var Γ ty),
      cancel (((Reads.vals Γ r₁).get boundVar).rename (underFront (fun v => residualBase.var v) L)) =
        cancel ((Reads.vals Γ r₂).get boundVar)
  | _ :: _, _, _, aligned, _, .head => congrArg Reads.head aligned
  | _ :: _, _, _, aligned, _, .tail boundVar =>
      reads_shiftCancel_eq_cancelAll (congrArg Reads.tail aligned) boundVar

theorem underFront_suffixWeaken {L Δ₀ Δ : Ctx} (residualBase : Suffix Δ₀ Δ) :
    @Eq (Renaming (L ++ Δ₀) (L ++ .unit :: Δ))
      (Renaming.comp (underFront (fun v => residualBase.var v) L)
        (underFront (Renaming.weaken .unit) L))
      (underFront (suffixWeaken residualBase) L) := by
  funext ty boundVar
  rcases splitVar_spec L boundVar with ⟨latent, _, rfl⟩ | ⟨residual, _, rfl⟩
  · simp only [Renaming.comp, underFront_inFront]
  · simp only [Renaming.comp, underFront_inBack, Renaming.weaken, suffixWeaken]

theorem through_each_weaken {L Δ₀ Δ Γ₀ Γ : Ctx} {B : Ty}
    {pack : Val (.unit :: Δ) B} {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ}
    {outerBase : Reads Δ₀ L Γ₀} {inner : Reads Δ L Γ}
    (aligned : shiftCancelReads residualBase outerBase = cancelAllReads (inner.drop sourceBase)) :
    Through.each (closing (Thin.id L) pack residualBase)
      (Reads.vals Γ₀ (outerBase.weaken B))
      (assignmentDrop (Reads.vals Γ (inner.weaken .unit)) sourceBase) := by
  intro ty boundVar
  rw [reads_vals_weaken_get, assignmentDrop_reads_vals, reads_drop_weaken, reads_vals_weaken_get]
  refine Through.reduce ?_
  rw [closing_weaken_subst, ← underFront_suffixWeaken, ← Phrase.rename_comp]
  have lhsEq := cancel_rename
    (((Reads.vals Γ₀ outerBase).get boundVar).rename (underFront (fun v => residualBase.var v) L))
    (underFront (Renaming.weaken .unit) L)
  have rhsEq := cancel_rename
    ((Reads.vals Γ₀ (inner.drop sourceBase)).get boundVar)
    (underFront (Renaming.weaken .unit) L)
  rw [lhsEq, rhsEq]
  exact congrArg (fun (p : Val (L ++ Δ) ty) => p.rename (underFront (Renaming.weaken .unit) L))
    (reads_shiftCancel_eq_cancelAll aligned boundVar)

theorem reads_weaken_defined {L Δ : Ctx} {B : Ty} :
    {Γ : Ctx} → {reads : Reads Δ L Γ} → reads.Defined → (reads.weaken B).Defined
  | [], .nil, _ => trivial
  | _ :: _, .cons _ _, safe => And.intro (Safe.rename _ _ safe.1) (reads_weaken_defined safe.2)
  | _, .same _, _ => trivial

theorem J.returnState {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ} {b : Frame Δ Γ}
    {value : Val Γ A} {value' : Val Δ A} {outer : Reads (b.cells.packTy A :: Δ₀) b.latents Γ₀}
    (reads : b.translate value = some value')
    (valueSafe : Safe value Measure.Set.univ) (stateSafe : Safe value' Measure.Set.univ)
    (outerThrough : Through.each (closing (Thin.id _) ((b.cells.pack value').weaken .unit) residualBase)
      (Reads.vals _ outer) (assignmentDrop (Reads.vals _ (b.reads.weaken .unit)) sourceBase))
    (outerSafe : outer.Defined) :
    J sourceBase residualBase b (Code.ret value)
      (Code.bind (Code.ret .unit) (Code.ret ((b.cells.pack value').weaken .unit)))
      ⟨b.latents, b.cells.unpack (.var .head),
        .cons ((b.cells.last (.var .head)).rename (inBack b.latents)) outer⟩ :=
  ⟨fun safe => (J.returnInto (b.cells.pack value') (Thin.id _) (cells := b.cells.unpack (.var .head))
    (reads := .cons ((b.cells.last (.var .head)).rename (inBack b.latents)) outer)
    valueSafe (Cells.pack_safe _ safe.cells stateSafe) (Cells.selected_id _)
    (Cells.unpack_weaken b.cells value' (.var .head) rfl)
    (Through.each_cons (state_read b reads) outerThrough)
    ⟨Cells.unpack_defined _ safe.cells (Safe.var _),
      And.intro (Safe.rename _ _ (Cells.last_safe _ (Safe.var _))) outerSafe⟩).holds safe⟩

theorem J.returnStateWeaken {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ} {b : Frame Δ Γ}
    {value : Val Γ A} {value' : Val Δ A} {outerBase : Reads Δ₀ b.latents Γ₀}
    (reads : b.translate value = some value')
    (valueSafe : Safe value Measure.Set.univ) (stateSafe : Safe value' Measure.Set.univ)
    (aligned : shiftCancelReads residualBase outerBase = cancelAllReads (b.reads.drop sourceBase))
    (outerSafe : outerBase.Defined) :
    J sourceBase residualBase b (Code.ret value)
      (Code.bind (Code.ret .unit) (Code.ret ((b.cells.pack value').weaken .unit)))
      ⟨b.latents, b.cells.unpack (.var .head),
        .cons ((b.cells.last (.var .head)).rename (inBack b.latents))
          (outerBase.weaken (b.cells.packTy A))⟩ :=
  J.returnState reads valueSafe stateSafe (through_each_weaken aligned) (reads_weaken_defined outerSafe)

theorem J.foldState {h₀ h₁ : Grade} {b : Frame Δ Γ} {initial : Code Γ g S}
    {step : Code (E :: S :: Γ) g S} {rows : Val Γ (.list E)}
    {initial' : Code Δ h₀ (b.cells.packTy S)}
    {step' : Code (E :: b.cells.packTy S :: Δ) h₁ (b.cells.packTy S)} {rows' : Val Δ (.list E)}
    (start : J .refl .refl b initial initial' (b.state S))
    (each : J (.cons (.cons .refl)) (.cons (.cons .refl)) ((b.state S).pass E) step step' (b.state S))
    (reads : b.translate rows = some rows') (rowsSafe : Safe rows Measure.Set.univ)
    (rowsSafe' : Safe rows' Measure.Set.univ) :
    J .refl .refl b (Code.foldM initial step rows)
      (Code.foldM (raiseRight h₁ initial') (raiseLeft h₀ step') rows') (b.state S) :=
  J.foldM start each reads rowsSafe rowsSafe'

/-- **A match that keeps the frame's cells.** `J.case` at the frame's state:
each arm ends with the cells the match was entered with, only their places
moved, and returns them packed with its value, so both arms leave the frame
`b.state S` and the residual carries no tag. -/
theorem J.caseState {C C' : Ty} {h₁ h₂ : Grade} {b : Frame Δ Γ}
    {v : Val Γ (.sum C C')} {w : Val Δ (.sum C C')}
    {M₁ : Code (C :: Γ) g S} {M₂ : Code (C' :: Γ) g S}
    {R₁ : Code (C :: Δ) h₁ (b.cells.packTy S)} {R₂ : Code (C' :: Δ) h₂ (b.cells.packTy S)}
    (reads : b.translate v = some w)
    (first : J (.cons .refl) (.cons .refl) (b.pass C) M₁ R₁ (b.state S))
    (second : J (.cons .refl) (.cons .refl) (b.pass C') M₂ R₂ (b.state S))
    (vSafe : Safe v Measure.Set.univ) (wSafe : Safe w Measure.Set.univ) :
    J .refl .refl b (Code.sumCases v M₁ M₂)
      (Code.sumCases w (raiseRight h₂ R₁) (raiseLeft h₁ R₂)) (b.state S) :=
  Case.J.case reads first second vSafe wSafe

syntax "reads_defined" : tactic

macro_rules
  | `(tactic| reads_defined) => `(tactic| first
      | (refine And.intro ?_ ?_
         · value_safe
         · reads_defined)
      | exact trivial)

syntax "state_reads_through" : tactic

macro_rules
  | `(tactic| state_reads_through) =>
      `(tactic| first
        | (refine Through.each_cons (through_dropPack rfl) ?_; state_reads_through)
        | (refine Through.each_cons (Through.reduce rfl) ?_; state_reads_through)
        | exact Through.each_nil)

macro "return_state" : tactic => `(tactic| (
  settle_frame
  first
    | (apply J.returnStateWeaken
       case' reads => read_call
       case' valueSafe => value_safe
       case' stateSafe => value_safe
       case' aligned => rfl
       case' outerSafe => reads_defined)
    | (apply J.lift; apply J.returnStateWeaken
       case' reads => read_call
       case' valueSafe => value_safe
       case' stateSafe => value_safe
       case' aligned => rfl
       case' outerSafe => reads_defined)
    | (apply J.returnState
       case' reads => read_call
       case' valueSafe => value_safe
       case' stateSafe => value_safe
       case' outerThrough => state_reads_through
       case' outerSafe => reads_defined)
    | (apply J.lift; apply J.returnState
       case' reads => read_call
       case' valueSafe => value_safe
       case' stateSafe => value_safe
       case' outerThrough => state_reads_through
       case' outerSafe => reads_defined)))

syntax "fold_state" " by " tacticSeq : tactic

macro_rules
  | `(tactic| fold_state by $body:tacticSeq) =>
      `(tactic| (
        seq_step
        focus
          with_names apply J.foldState
          case' start =>
            try (try apply J.lift; return_state)
          case' each =>
            focus $body
            all_goals try (try apply J.lift; return_state)
          case' reads => rfl
          case' rowsSafe => value_safe
          case' rowsSafe' => value_safe))

/-- `fold_cell F by <turn>` derives a loop whose state is a latent: the state is
drawn before the loop from the family `F`, each turn rebinds it, and the loop
returns it. The initial draw is deferred, and the frame it leaves, one root
cell of `F` that the state reads, is the frame the loop keeps (`J.foldM`). The
turn is written with the ordinary commands and is closed by `return_cell`,
which keeps the cell the returned state reads and drops the rest.
`drawing <fact>` gives the fact that the initial statement draws from `F` when
it is not a call of `F`'s draw at one argument. -/
syntax "fold_cell " term (" drawing " term)? " by " tacticSeq : tactic

macro_rules
  | `(tactic| fold_cell $family:term $[drawing $fact:term]? by $body:tacticSeq) => do
      let draws ← match fact with
        | some fact => `(tactic| exact $fact)
        | none => `(tactic| exact RePPL.Inference.Marginal.Frame.CallFacts.draws_call₁ (D := $family) rfl)
      `(tactic| (
        first | (with_names apply J.seq) | (with_names skip)
        focus
          with_names apply J.foldM
          case' start =>
            try apply J.lift
            apply J.defer (D := $family)
            $draws:tactic
          case' each =>
            focus $body
            all_goals try return_cell
          case' reads => rfl
          case' rowsSafe => value_safe
          case' rowsSafe' => value_safe))

/-- `case_arms (<first>) (<second>)` derives a match whose arms keep the frame's
cells (`J.caseState`), with one script per arm; `return_state` ends an arm. -/
syntax "case_arms " "(" tacticSeq ")" " (" tacticSeq ")" : tactic

macro_rules
  | `(tactic| case_arms ($left:tacticSeq) ($right:tacticSeq)) => `(tactic| (
      seq_step
      focus
        with_names apply J.caseState
        case' reads => rfl
        case' first => focus $left
        case' second => focus $right
        all_goals value_safe))

end RePPL.Inference.Marginal.Frame.State
