module

public import RePPL.Ch.Syntax.Binding.Call
public import RePPL.Inference.Marginal.Frame.Thin

@[expose] public section

namespace RePPL.Inference.Marginal.Frame.Close

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append

variable {Γ Γ₀ Δ Δ₀ Δ' L L' L₁ : Ctx} {A B V result : Ty} {g h : Grade}

def takeFirst {Γ : Ctx} {S T : Ty} : Val Γ (.product S T) → Val Γ S
  | .pair first _ => first
  | pair => .projectFirst pair

def takeSecond {Γ : Ctx} {S T : Ty} : Val Γ (.product S T) → Val Γ T
  | .pair _ second => second
  | pair => .projectSecond pair

def cancel : {Γ : Ctx} → {judgment : Judgment} → Phrase Γ judgment → Phrase Γ judgment
  | _, _, .pair first second => .pair (cancel first) (cancel second)
  | _, _, .projectFirst pair => takeFirst (cancel pair)
  | _, _, .projectSecond pair => takeSecond (cancel pair)
  | _, _, .unary op operand => .unary op (cancel operand)
  | _, _, .binary op left right => .binary op (cancel left) (cancel right)
  | _, _, phrase => phrase

def Through (σ : Substitution Δ' Δ) {T : Ty} (a : Val Δ' T) (v : Val Δ T) : Prop :=
  ∀ (substituted : Safe (a.subst σ) Measure.Set.univ) (safe : Safe v Measure.Set.univ)
    (input : (environment Δ).Carrier),
    Safe.Meaning.meaning (a.subst σ) substituted input = Safe.Meaning.meaning v safe input

def Through.each (σ : Substitution Δ' Δ) {Γ : Ctx} (values' : Assignment Δ' Γ) (values : Assignment Δ Γ) : Prop :=
  ∀ {ty : Ty} (boundVar : Var Γ ty), Through σ (values'.get boundVar) (values.get boundVar)

inductive Cells.Through (σ : Substitution Δ' Δ) : {L : Ctx} → Cells Δ' L → Cells Δ L → Prop
  | nil : Cells.Through σ .nil .nil
  | cons {V : Ty} {L : Ctx} {stat param : Ty} {family : DrawFamily stat V}
      {place : Val Δ' param} {place' : Val Δ param} {statistic : Val (param :: L) stat}
      {rest : Cells Δ' L} {rest' : Cells Δ L} :
      Close.Through σ place place' → Cells.Through σ rest rest' →
        Cells.Through σ (.cons ⟨stat, family, param, place, statistic⟩ rest)
          (.cons ⟨stat, family, param, place', statistic⟩ rest')

def Cells.keep : {L₁ : Ctx} → Suffix L' L₁ → Cells Δ L₁ → Cells Δ L'
  | _, .refl, cells => cells
  | _, .cons ending, .cons _ rest => keep ending rest
termination_by structural _ kept => kept

def Reads.vals : (Γ : Ctx) → Reads Δ L Γ → Assignment (L ++ Δ) Γ
  | [], _ => .nil
  | _ :: Γ, reads => .cons reads.head (vals Γ reads.tail)

def assignmentTail : Assignment Δ (A :: Γ) → Assignment Δ Γ
  | .cons _ rest => rest
  | .base images => .base fun boundVar => images (.tail boundVar)

def assignmentDrop : {Γ : Ctx} → Assignment Δ Γ → Suffix Γ₀ Γ → Assignment Δ Γ₀
  | _, values, .refl => values
  | _, values, .cons ending => assignmentDrop (assignmentTail values) ending
termination_by structural _ _ ending => ending

def restrict (values : Assignment Δ (A :: Γ)) (sourceBase : Suffix Γ₀ Γ) : Assignment Δ (A :: Γ₀) :=
  .cons (values.get .head) (assignmentDrop (assignmentTail values) sourceBase)

def keptVar (sourceBase : Suffix Γ₀ Γ) : Renaming (A :: Γ₀) (A :: Γ)
  | _, .head => .head
  | _, .tail boundVar => .tail (sourceBase.var boundVar)

theorem rename_keptVar_refl {Γ : Ctx} {A : Ty} {judgment : Judgment} (phrase : Phrase (A :: Γ) judgment) :
    phrase.rename (keptVar Suffix.refl) = phrase := by
  have same : (keptVar Suffix.refl : Renaming (A :: Γ) (A :: Γ)) = @Renaming.id (A :: Γ) := by
    funext ty boundVar
    cases boundVar <;> rfl
  rw [same, Phrase.rename_id]

export RePPL.Ch.Syntax.Binding.Append (splitVar)

def closingResidual (pack : Val (B :: Δ) result) (residualBase : Suffix Δ₀ Δ) :
    Substitution (result :: Δ₀) (B :: Δ)
  | _, .head => pack
  | _, .tail boundVar => .var (.tail (residualBase.var boundVar))

def closing (kept : Thin L' L₁) (pack : Val (B :: Δ) result) (residualBase : Suffix Δ₀ Δ) :
    Substitution (L' ++ result :: Δ₀) (L₁ ++ B :: Δ) := fun boundVar =>
  Sum.elim (fun latent => .var (inFront (kept.var latent)))
    (fun residual => (closingResidual pack residualBase residual).rename (inBack L₁))
    (splitVar L' boundVar)

theorem meaning_congr {Γ : Ctx} {judgment : Judgment} {phrase phrase' : Phrase Γ judgment}
    (equal : phrase = phrase') (safe : Safe phrase Measure.Set.univ)
    (safe' : Safe phrase' Measure.Set.univ) :
    Safe.Meaning.meaning phrase safe = Safe.Meaning.meaning phrase' safe' := by
  subst equal
  rfl

theorem takeFirst_safe {Γ : Ctx} {S T : Ty} (pair : Val Γ (.product S T))
    (safe : Safe pair Measure.Set.univ) : Safe (takeFirst pair) Measure.Set.univ := by
  unfold takeFirst
  split
  · exact Safe.pair_first safe
  · exact Safe.projectFirst safe

theorem takeSecond_safe {Γ : Ctx} {S T : Ty} (pair : Val Γ (.product S T))
    (safe : Safe pair Measure.Set.univ) : Safe (takeSecond pair) Measure.Set.univ := by
  unfold takeSecond
  split
  · exact Safe.pair_second safe
  · exact Safe.projectSecond safe

theorem takeFirst_meaning {Γ : Ctx} {S T : Ty} (pair : Val Γ (.product S T))
    (safe : Safe pair Measure.Set.univ) (input : (environment Γ).Carrier) :
    ∀ taken : Safe (takeFirst pair) Measure.Set.univ,
      Safe.Meaning.meaning (takeFirst pair) taken input = (Safe.Meaning.meaning pair safe input).1 := by
  unfold takeFirst
  split
  · exact fun taken => congrArg Prod.fst
      (Safe.Rules.pair_apply _ _ safe taken (Safe.pair_second safe) input).symm
  · exact fun taken => Safe.Rules.projectFirst_apply _ taken safe input

theorem takeSecond_meaning {Γ : Ctx} {S T : Ty} (pair : Val Γ (.product S T))
    (safe : Safe pair Measure.Set.univ) (input : (environment Γ).Carrier) :
    ∀ taken : Safe (takeSecond pair) Measure.Set.univ,
      Safe.Meaning.meaning (takeSecond pair) taken input = (Safe.Meaning.meaning pair safe input).2 := by
  unfold takeSecond
  split
  · exact fun taken => congrArg Prod.snd
      (Safe.Rules.pair_apply _ _ safe (Safe.pair_first safe) taken input).symm
  · exact fun taken => Safe.Rules.projectSecond_apply _ taken safe input

theorem cancel_sound {Γ : Ctx} {judgment : Judgment} (phrase : Phrase Γ judgment) :
    ∀ safe : Safe phrase Measure.Set.univ, ∃ cancelled : Safe (cancel phrase) Measure.Set.univ,
      ∀ input, Safe.Meaning.meaning (cancel phrase) cancelled input = Safe.Meaning.meaning phrase safe input := by
  induction phrase with
  | pair first second firstAt secondAt =>
      intro safe
      obtain ⟨firstSafe, firstSame⟩ := firstAt (Safe.pair_first safe)
      obtain ⟨secondSafe, secondSame⟩ := secondAt (Safe.pair_second safe)
      exact ⟨Safe.pair firstSafe secondSafe, fun input =>
        (Safe.Rules.pair_apply _ _ (Safe.pair firstSafe secondSafe) firstSafe secondSafe input).trans
          ((Prod.ext (firstSame input) (secondSame input)).trans
            (Safe.Rules.pair_apply _ _ safe (Safe.pair_first safe) (Safe.pair_second safe) input).symm)⟩
  | projectFirst pair pairAt =>
      intro safe
      obtain ⟨pairSafe, pairSame⟩ := pairAt (Safe.projectFirst_child safe)
      exact ⟨takeFirst_safe _ pairSafe, fun input =>
        (takeFirst_meaning _ pairSafe input _).trans ((congrArg Prod.fst (pairSame input)).trans
          (Safe.Rules.projectFirst_apply pair safe (Safe.projectFirst_child safe) input).symm)⟩
  | projectSecond pair pairAt =>
      intro safe
      obtain ⟨pairSafe, pairSame⟩ := pairAt (Safe.projectSecond_child safe)
      exact ⟨takeSecond_safe _ pairSafe, fun input =>
        (takeSecond_meaning _ pairSafe input _).trans ((congrArg Prod.snd (pairSame input)).trans
          (Safe.Rules.projectSecond_apply pair safe (Safe.projectSecond_child safe) input).symm)⟩
  | unary op operand operandAt =>
      intro safe
      obtain ⟨operandSafe, operandSame⟩ := operandAt (Safe.unary_operand safe)
      exact ⟨Safe.unary op operandSafe, fun input =>
        (Safe.Values.unary_apply op _ (Safe.unary op operandSafe) operandSafe input).trans
          ((congrArg (Space.Operations.unaryValue op) (operandSame input)).trans
            (Safe.Values.unary_apply op operand safe (Safe.unary_operand safe) input).symm)⟩
  | binary op left right leftAt rightAt =>
      intro safe
      obtain ⟨leftSafe, leftSame⟩ := leftAt (Safe.binary_left safe)
      obtain ⟨rightSafe, rightSame⟩ := rightAt (Safe.binary_right safe)
      exact ⟨Safe.binary op leftSafe rightSafe, fun input =>
        (Safe.Values.binary_apply op _ _ (Safe.binary op leftSafe rightSafe) leftSafe rightSafe input).trans
          ((congrArg (Space.Operations.binaryValue op) (Prod.ext (leftSame input) (rightSame input))).trans
            (Safe.Values.binary_apply op left right safe (Safe.binary_left safe) (Safe.binary_right safe)
              input).symm)⟩
  | _ => exact fun safe => ⟨safe, fun _ => rfl⟩

theorem Through.each_nil {σ : Substitution Δ' Δ} : Through.each σ (Γ := []) .nil .nil :=
  fun boundVar => nomatch boundVar

theorem Through.each_cons {σ : Substitution Δ' Δ} {T : Ty} {a : Val Δ' T} {v : Val Δ T}
    {rest : Assignment Δ' Γ} {rest' : Assignment Δ Γ} (head : Through σ a v) (tail : Through.each σ rest rest') :
    Through.each σ (.cons a rest) (.cons v rest') := fun boundVar =>
  match boundVar with
  | .head => head
  | .tail boundVar => tail boundVar

theorem Through.reduce {σ : Substitution Δ' Δ} {T : Ty} {a : Val Δ' T} {v : Val Δ T}
    (same : cancel (a.subst σ) = cancel v) : Through σ a v := fun substituted safe input => by
  obtain ⟨left, leftSame⟩ := cancel_sound _ substituted
  obtain ⟨right, rightSame⟩ := cancel_sound _ safe
  exact (leftSame input).symm.trans
    ((congrArg (fun meaning => meaning input) (meaning_congr same left right)).trans (rightSame input))

theorem Through.ofEq {σ : Substitution Δ' Δ} {T : Ty} {a : Val Δ' T} {v : Val Δ T}
    (same : a.subst σ = v) : Through σ a v := fun substituted safe input =>
  congrArg (fun meaning => meaning input) (meaning_congr same substituted safe)

theorem Through.sound {σ : Substitution Δ' Δ}
    (images : ∀ {ty : Ty} (boundVar : Var Δ' ty), Safe (σ boundVar) Measure.Set.univ)
    (input : (environment Δ).Carrier) (original : (environment Δ').Carrier)
    (agreement : ∀ {ty : Ty} (boundVar : Var Δ' ty),
      Safe.Meaning.meaning (σ boundVar) (images boundVar) input = Space.Types.lookup boundVar original)
    {T : Ty} {a : Val Δ' T} {v : Val Δ T} (through : Through σ a v) (aSafe : Safe a Measure.Set.univ)
    (vSafe : Safe v Measure.Set.univ) :
    Safe.Meaning.meaning a aSafe original = Safe.Meaning.meaning v vSafe input :=
  (Safe.Meaning.subst_at _ aSafe σ images (Safe.subst _ σ images aSafe) input original agreement).symm.trans
    (through _ vSafe input)

theorem Through.subst {K : Ctx} {σ : Substitution Δ' Δ} {τ : Substitution K Δ'} {θ : Substitution K Δ}
    (σSafe : ∀ {ty : Ty} (boundVar : Var Δ' ty), Safe (σ boundVar) Measure.Set.univ)
    (τSafe : ∀ {ty : Ty} (boundVar : Var K ty), Safe (τ boundVar) Measure.Set.univ)
    (θSafe : ∀ {ty : Ty} (boundVar : Var K ty), Safe (θ boundVar) Measure.Set.univ)
    (images : ∀ {ty : Ty} (boundVar : Var K ty), Through σ (τ boundVar) (θ boundVar))
    {T : Ty} {r : Val K T} {v : Val Δ T} (rSafe : Safe r Measure.Set.univ) (through : Through θ r v) :
    Through σ (r.subst τ) v := fun substituted safe input => by
  let pulledσ : (environment Δ').Carrier := Space.Traversal.assemble
    (fun boundVar => Safe.Meaning.meaning (σ boundVar) (σSafe boundVar)) input
  let pulledθ : (environment K).Carrier := Space.Traversal.assemble
    (fun boundVar => Safe.Meaning.meaning (θ boundVar) (θSafe boundVar)) input
  have atσ : ∀ {ty : Ty} (boundVar : Var Δ' ty),
      Safe.Meaning.meaning (σ boundVar) (σSafe boundVar) input = Space.Types.lookup boundVar pulledσ :=
    fun boundVar => (Space.Traversal.lookup_assemble
      (fun boundVar => Safe.Meaning.meaning (σ boundVar) (σSafe boundVar)) boundVar input).symm
  have atθ : ∀ {ty : Ty} (boundVar : Var K ty),
      Safe.Meaning.meaning (θ boundVar) (θSafe boundVar) input = Space.Types.lookup boundVar pulledθ :=
    fun boundVar => (Space.Traversal.lookup_assemble
      (fun boundVar => Safe.Meaning.meaning (θ boundVar) (θSafe boundVar)) boundVar input).symm
  have atτ : ∀ {ty : Ty} (boundVar : Var K ty),
      Safe.Meaning.meaning (τ boundVar) (τSafe boundVar) pulledσ = Space.Types.lookup boundVar pulledθ :=
    fun boundVar =>
      (Safe.Meaning.subst_at _ (τSafe boundVar) σ σSafe (Safe.subst _ σ σSafe (τSafe boundVar)) input
        pulledσ atσ).symm.trans ((images boundVar _ (θSafe boundVar) input).trans (atθ boundVar))
  have rτ := Safe.subst r τ τSafe rSafe
  exact (Safe.Meaning.subst_at _ rτ σ σSafe substituted input pulledσ atσ).trans
    ((Safe.Meaning.subst_at r rSafe τ τSafe rτ pulledσ pulledθ atτ).trans
      ((Safe.Meaning.subst_at r rSafe θ θSafe (Safe.subst r θ θSafe rSafe) input pulledθ atθ).symm.trans
        (through _ safe input)))

theorem Cells.Through.law {σ : Substitution Δ' Δ}
    (images : ∀ {ty : Ty} (boundVar : Var Δ' ty), Safe (σ boundVar) Measure.Set.univ)
    (input : (environment Δ).Carrier) (original : (environment Δ').Carrier)
    (agreement : ∀ {ty : Ty} (boundVar : Var Δ' ty),
      Safe.Meaning.meaning (σ boundVar) (images boundVar) input = Space.Types.lookup boundVar original)
    {cells' : Cells Δ' L} {cells : Cells Δ L} (through : Cells.Through σ cells' cells) :
    ∀ (safe' : cells'.Defined) (safe : cells.Defined), cells'.law safe' original = cells.law safe input := by
  induction through with
  | nil => exact fun _ _ => rfl
  | @cons V L stat param family place place' statistic rest rest' placeThrough _ inner =>
      intro safe' safe
      have placeAt := placeThrough.sound @images input original @agreement safe'.1 safe.1
      show SFinite.bindContext _ _ _ = SFinite.bindContext _ _ _
      rw [SFinite.bindContext_apply, SFinite.bindContext_apply, inner safe'.2.2 safe.2.2]
      refine SFinite.bind_congr rfl fun latent => ?_
      show SFinite.bindContext (Cell.kernel _ safe'.1 safe'.2.1) _ (original, latent) =
        SFinite.bindContext (Cell.kernel _ safe.1 safe.2.1) _ (input, latent)
      rw [SFinite.bindContext_apply, SFinite.bindContext_apply]
      refine SFinite.bind_congr ?_ fun _ => rfl
      exact congrArg
        (fun place => Marginal.law family.draw family.drawSafe
          (Safe.Meaning.meaning statistic safe.2.1 (place, latent), ()))
        placeAt

theorem Cells.keep_defined : {L₁ : Ctx} → (kept : Suffix L' L₁) → (cells : Cells Δ L₁) →
    cells.Defined → (Cells.keep kept cells).Defined
  | _, .refl, _, safe => safe
  | _, .cons ending, .cons _ rest, safe => keep_defined ending rest safe.2.2

theorem Cells.selected_ofSuffix : {L₁ : Ctx} → (kept : Suffix L' L₁) → (cells : Cells Δ L₁) →
    Cells.Selected (Thin.ofSuffix kept) cells (Cells.keep kept cells)
  | _, .refl, cells => by
      unfold Thin.ofSuffix Cells.keep
      exact Cells.selected_id cells
  | _, .cons ending, .cons _ rest => .drop (selected_ofSuffix ending rest)

theorem suffixTail_var : {Γ Δ : Ctx} → (ending : Suffix (A :: Γ) Δ) → ∀ {ty : Ty} (boundVar : Var Γ ty),
    (suffixTail ending).var boundVar = ending.var (.tail boundVar)
  | _, _, .refl, _, _ => rfl
  | _, _, .cons ending, _, boundVar => congrArg Var.tail (suffixTail_var ending boundVar)

theorem Reads.vals_get : (Γ : Ctx) → (reads : Reads Δ L Γ) → ∀ {ty : Ty} (boundVar : Var Γ ty),
    (Reads.vals Γ reads).get boundVar = reads.subst boundVar
  | _ :: _, .cons _ _, _, .head => rfl
  | _ :: Γ, .cons _ rest, _, .tail boundVar => vals_get Γ rest boundVar
  | _ :: _, .same _, _, .head => rfl
  | _ :: Γ, .same ending, _, .tail boundVar =>
      (vals_get Γ (.same (suffixTail ending)) boundVar).trans
        (congrArg (fun image => Phrase.var (inBack L image)) (suffixTail_var ending boundVar))

theorem argsTail_get : (values : Assignment Δ (A :: Γ)) → ∀ {ty : Ty} (boundVar : Var Γ ty),
    (assignmentTail values).get boundVar = values.get (.tail boundVar)
  | .cons _ _, _, _ => rfl
  | .base _, _, _ => rfl

theorem argsDrop_get : {Γ : Ctx} → (values : Assignment Δ Γ) → (ending : Suffix Γ₀ Γ) →
    ∀ {ty : Ty} (boundVar : Var Γ₀ ty),
      (assignmentDrop values ending).get boundVar = values.get (ending.var boundVar)
  | _, _, .refl, _, _ => rfl
  | _, values, .cons ending, _, boundVar =>
      (argsDrop_get (assignmentTail values) ending boundVar).trans (argsTail_get values _)

theorem Reads.restrict_get (reads : Reads Δ L (A :: Γ)) (sourceBase : Suffix Γ₀ Γ) :
    ∀ {ty : Ty} (boundVar : Var (A :: Γ₀) ty),
      (restrict (Reads.vals _ reads) sourceBase).get boundVar =
        reads.subst (keptVar sourceBase boundVar)
  | _, .head => Reads.vals_get _ reads .head
  | _, .tail boundVar =>
      (argsDrop_get _ sourceBase boundVar).trans ((argsTail_get _ _).trans
        (Reads.vals_get _ reads (.tail (sourceBase.var boundVar))))

theorem lookup_keptVar (sourceBase : Suffix Γ₀ Γ) (point : (environment (A :: Γ)).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (A :: Γ₀) ty),
      Space.Types.lookup (keptVar sourceBase boundVar) point =
        Space.Types.lookup boundVar
          (Space.productMap (Hom.identity (space A)) sourceBase.env point)
  | _, .head => rfl
  | _, .tail boundVar => Suffix.lookup_env sourceBase boundVar point.2

theorem lookup_front (L : Ctx) (front : (environment L).Carrier) (back : (environment Δ).Carrier)
    {ty : Ty} (boundVar : Var L ty) :
    Space.Types.lookup (inFront (Δ := Δ) boundVar) (joinOf (Γ₀ := Δ) L (front, back)) =
      Space.Types.lookup boundVar front :=
  (lookup_inFront boundVar _).trans (congrArg (Space.Types.lookup boundVar) (frontOf_joinOf L front back))

theorem lookup_back (L : Ctx) (front : (environment L).Carrier) (back : (environment Δ).Carrier)
    {ty : Ty} (boundVar : Var Δ ty) :
    Space.Types.lookup (inBack L boundVar) (joinOf (Γ₀ := Δ) L (front, back)) =
      Space.Types.lookup boundVar back :=
  (lookup_inBack L boundVar _).trans (congrArg (Space.Types.lookup boundVar) (backOf_joinOf L front back))

theorem splitVar_spec : (L : Ctx) → ∀ {ty : Ty} (boundVar : Var (L ++ Δ) ty),
    (∃ latent, splitVar L boundVar = .inl latent ∧ inFront (Δ := Δ) latent = boundVar) ∨
      (∃ residual, splitVar L boundVar = .inr residual ∧ inBack L residual = boundVar)
  | [], _, boundVar => .inr ⟨boundVar, rfl, rfl⟩
  | _ :: _, _, .head => .inl ⟨.head, rfl, rfl⟩
  | _ :: L, _, .tail boundVar => by
      rcases splitVar_spec L boundVar with ⟨latent, split, at_⟩ | ⟨residual, split, at_⟩
      · refine .inl ⟨.tail latent, ?_, congrArg Var.tail at_⟩
        show Sum.map _ _ (splitVar L boundVar) = _
        rw [split]
        rfl
      · refine .inr ⟨residual, ?_, congrArg Var.tail at_⟩
        show Sum.map _ _ (splitVar L boundVar) = _
        rw [split]
        rfl

theorem closingResidual_safe (pack : Val (B :: Δ) result) (residualBase : Suffix Δ₀ Δ)
    (packSafe : Safe pack Measure.Set.univ) : ∀ {ty : Ty} (boundVar : Var (result :: Δ₀) ty),
    Safe (closingResidual pack residualBase boundVar) Measure.Set.univ
  | _, .head => packSafe
  | _, .tail _ => Safe.var _

theorem closingResidual_at (pack : Val (B :: Δ) result) (residualBase : Suffix Δ₀ Δ)
    (packSafe : Safe pack Measure.Set.univ) (point : (environment (B :: Δ)).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (result :: Δ₀) ty),
      Safe.Meaning.meaning (closingResidual pack residualBase boundVar)
          (closingResidual_safe pack residualBase packSafe boundVar) point =
        Space.Types.lookup boundVar
          ((Safe.Meaning.meaning pack packSafe point, residualBase.env point.2) :
            (environment (result :: Δ₀)).Carrier)
  | _, .head => rfl
  | _, .tail boundVar =>
      (Safe.Values.var_apply _ _ _).trans (Suffix.lookup_env residualBase boundVar point.2)

theorem closing_safe (kept : Thin L' L₁) (pack : Val (B :: Δ) result) (residualBase : Suffix Δ₀ Δ)
    (packSafe : Safe pack Measure.Set.univ) {ty : Ty} (boundVar : Var (L' ++ result :: Δ₀) ty) :
    Safe (closing kept pack residualBase boundVar) Measure.Set.univ := by
  unfold closing
  rcases splitVar_spec L' boundVar with ⟨latent, split, _⟩ | ⟨residual, split, _⟩
  · rw [split]
    exact Safe.var _
  · rw [split]
    exact Safe.rename _ _ (closingResidual_safe pack residualBase packSafe residual)

theorem closing_at (kept : Thin L' L₁) (pack : Val (B :: Δ) result) (residualBase : Suffix Δ₀ Δ)
    (packSafe : Safe pack Measure.Set.univ) (latent : (environment L₁).Carrier)
    (point : (environment (B :: Δ)).Carrier) {ty : Ty} (boundVar : Var (L' ++ result :: Δ₀) ty) :
    ∀ safe : Safe (closing kept pack residualBase boundVar) Measure.Set.univ,
      Safe.Meaning.meaning (closing kept pack residualBase boundVar) safe
          (joinOf (Γ₀ := B :: Δ) L₁ (latent, point)) =
        Space.Types.lookup boundVar
          (joinOf (Γ₀ := result :: Δ₀) L'
            (kept.env latent, (Safe.Meaning.meaning pack packSafe point, residualBase.env point.2))) := by
  unfold closing
  rcases splitVar_spec L' boundVar with ⟨front, split, at_⟩ | ⟨back, split, at_⟩
  · subst at_
    rw [split]
    intro safe
    exact (Safe.Values.var_apply _ _ _).trans
      ((lookup_front L₁ latent point (kept.var front)).trans
        ((Thin.lookup_env kept front latent).trans (lookup_front L' _ _ front).symm))
  · subst at_
    rw [split]
    intro safe
    exact (Safe.Meaning.rename_at _ (closingResidual_safe pack residualBase packSafe back) (inBack L₁)
        safe _ point fun inner => lookup_back L₁ latent point inner).trans
      ((closingResidual_at pack residualBase packSafe point back).trans (lookup_back L' _ _ back).symm)

section Adapting

variable {D : Ty} {h' : Grade}

noncomputable def runBeside {X : Space.{0, 0} SFinite.realSource} (exit : Hom (environment (D :: Δ)) X)
    (residual : (environment Δ).Carrier) : Hom (space D) X :=
  Hom.comp exit (Space.pair (Hom.identity (space D)) (Hom.constant (space D) (environment Δ) residual))

theorem Marg.adapt {K : Space.{0, 0} SFinite.realSource} {P : (environment Δ).Carrier → Prop}
    {entry : Hom (environment Δ) (SFinite.object (environment Γ))}
    {M : Code Γ g A} {keep : Hom (environment (A :: Γ)) K} {R : Code Δ h B}
    {exit : Hom (environment (B :: Δ)) (SFinite.object K)}
    {Q : (environment (B :: Δ)).Carrier → Prop}
    (judgment : Marg P entry M keep R exit Q) (S : Code (B :: Δ) h' D) (SSafe : Safe S Measure.Set.univ)
    {exit' : Hom (environment (D :: Δ)) (SFinite.object K)}
    {Q' : (environment (D :: Δ)).Carrier → Prop}
    (exitAt : ∀ point, Q point → exit point = SFinite.bind (law S SSafe point) (runBeside exit' point.2))
    (keepsAt : ∀ point, Q point →
      SFinite.Concentrated (law S SSafe point) fun result => Q' (result, point.2)) :
    Marg P entry M keep (Phrase.bind R S) exit' Q' := by
  have residualSafe : Safe (Phrase.bind R S) Measure.Set.univ := Safe.bind judgment.residualSafe SSafe
  refine ⟨judgment.sourceSafe, residualSafe, fun residual holds => ?_, fun residual holds => ?_⟩
  · have square := judgment.commutes residual holds
    unfold Commutes at square ⊢
    rw [square, keepAll_bind R S residualSafe judgment.residualSafe SSafe residual,
      SFinite.bind_assoc, SFinite.bind_assoc]
    refine judgment.keepsAll residual holds _ _ fun point here => ?_
    rw [exitAt point here]
    show _ = SFinite.bind (kept S SSafe (Hom.identity _) point)
      (Hom.comp (SFinite.extend exit') (Hom.comp (SFinite.unit _) dropMiddle))
    rw [kept_apply, SFinite.bind_assoc]
    refine SFinite.bind_congr rfl fun result => ?_
    show _ = SFinite.bind (SFinite.pure _ (result, point))
      (Hom.comp (SFinite.extend exit') (Hom.comp (SFinite.unit _) dropMiddle))
    rw [SFinite.pure_bind]
    show _ = SFinite.bind (SFinite.pure _ (result, point.2)) exit'
    rw [SFinite.pure_bind]
    rfl
  · rw [law_bind R S residualSafe judgment.residualSafe SSafe residual]
    exact concentrated_bind (judgment.keeps residual holds) fun result here => keepsAt (result, residual) here

structure _root_.RePPL.Inference.Marginal.Frame.Frame.Closes {Γ₁ Δ₁ : Ctx}
    (sourceRest : Suffix Γ₁ Γ₀) (residualRest : Suffix Δ₁ Δ₀) (mid : Frame (B :: Δ₀) (A :: Γ₀))
    (S : Code (B :: Δ₀) h' D) (after : Frame (D :: Δ₁) (A :: Γ₁)) : Prop where
  safe : mid.Defined → Safe S Measure.Set.univ
  adapts : ∀ defined : mid.Defined, ∃ defined' : after.Defined, ∀ point,
    SFinite.map (Space.productMap (Hom.identity (space A)) sourceRest.env)
        ((mid.drawn defined).entry point) =
      SFinite.bind (law S (safe defined) point)
        (runBeside (Hom.comp (after.drawn defined').entry
          (Space.productMap (Hom.identity (space D)) residualRest.env)) point.2)

theorem J.close {Γ₁ Δ₁ : Ctx} {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ}
    {sourceRest : Suffix Γ₁ Γ₀} {residualRest : Suffix Δ₁ Δ₀} {sourceKept : Suffix Γ₁ Γ}
    {residualKept : Suffix Δ₁ Δ} {b : Frame Δ Γ} {M : Code Γ g A} {R : Code Δ h B}
    {mid : Frame (B :: Δ₀) (A :: Γ₀)} {after : Frame (D :: Δ₁) (A :: Γ₁)} {S : Code (B :: Δ₀) h' D}
    {S' : Code (B :: Δ) h' D} (inner : J sourceBase residualBase b M R mid)
    (closes : mid.Closes sourceRest residualRest S after)
    (placed : S' = S.rename (keptVar residualBase) := by
      first | rfl | exact (RePPL.Inference.Marginal.Frame.Close.rename_keptVar_refl _).symm) :
    J sourceKept residualKept b M (Code.bind R S') after := by
  subst placed
  have SSafe := closes.safe
  refine ⟨fun safe => ?_⟩
  obtain ⟨midSafe, marg⟩ := inner.holds safe
  obtain ⟨safe', entries⟩ := closes.adapts midSafe
  have keeps : Space.productMap (Hom.identity (space A)) sourceKept.env =
      Hom.comp (Space.productMap (Hom.identity (space A)) sourceRest.env)
        (Space.productMap (Hom.identity (space A)) sourceBase.env) :=
    Hom.ext fun point => Prod.ext rfl (Suffix.env_comp sourceBase sourceRest sourceKept point.2)
  have mapped := marg.map (Space.productMap (Hom.identity (space A)) sourceRest.env)
  rw [← keeps] at mapped
  refine ⟨safe', Marg.adapt mapped _ (Safe.rename _ _ (SSafe midSafe)) (fun point _ => ?_) fun _ _ =>
    concentrated_of_forall fun _ => trivial⟩
  have pulled : Space.Renaming.renameEnvironment (keptVar residualBase) point =
      Space.productMap (Hom.identity (space B)) residualBase.env point :=
    environment_ext fun boundVar =>
      (Space.Traversal.lookup_assemble _ boundVar point).trans (lookup_keptVar residualBase point boundVar)
  rw [law_rename S (keptVar residualBase) (SSafe midSafe) _ point, pulled]
  refine (entries (Space.productMap (Hom.identity (space B)) residualBase.env point)).trans
    (congrArg (SFinite.bind _) (Hom.ext fun result => ?_))
  show (after.drawn safe').entry (result, residualRest.env (residualBase.env point.2)) =
    (after.drawn safe').entry (result, residualKept.env point.2)
  rw [Suffix.env_comp residualBase residualRest residualKept point.2]

section Selecting

def _root_.RePPL.Inference.Marginal.Frame.Cells.PlacesSafe {Θ : Ctx} : {L : Ctx} → Cells Θ L → Prop
  | _, .nil => True
  | _, .cons cell rest => Safe cell.place Measure.Set.univ ∧ rest.PlacesSafe

theorem _root_.RePPL.Inference.Marginal.Frame.Cells.Selected.placesSafe {Θ : Ctx} {kept : Thin L' L₁}
    {cells : Cells Θ L₁} {selected : Cells Θ L'} (selects : Cells.Selected kept cells selected) :
    cells.Defined → selected.PlacesSafe := by
  induction selects with
  | nil => intro _; trivial
  | keep _ _ inner => intro safe; exact ⟨safe.1, inner safe.2.2⟩
  | drop _ inner => intro safe; exact inner safe.2.2

theorem _root_.RePPL.Inference.Marginal.Frame.Close.Cells.Through.defined {Θ Θ' : Ctx}
    {σ : Substitution Θ' Θ} {cells' : Cells Θ' L'} {cells : Cells Θ L'}
    (through : Cells.Through σ cells' cells) : cells'.Defined → cells.PlacesSafe → cells.Defined := by
  induction through with
  | nil => intro _ _; trivial
  | cons _ _ inner => intro safe' places; exact ⟨places.1, safe'.2.1, inner safe'.2.2 places.2⟩

end Selecting

theorem _root_.RePPL.Inference.Marginal.Frame.Frame.Closes.pack {Γ₁ Δ₁ : Ctx}
    {sourceRest : Suffix Γ₁ Γ₀} {residualRest : Suffix Δ₁ Δ₀}
    {mid : Frame (B :: Δ₀) (A :: Γ₀)} {pack : Val (B :: Δ₀) D} {after : Frame (D :: Δ₁) (A :: Γ₁)}
    {selected : Cells (B :: Δ₀) after.latents}
    (kept : Thin after.latents mid.latents) (selects : Cells.Selected kept mid.cells selected)
    (cells : mid.Defined → Cells.Through (closingResidual pack residualRest) after.cells selected)
    (reads : mid.Defined → Through.each (closing kept pack residualRest) (Reads.vals _ after.reads)
      (restrict (Reads.vals _ mid.reads) sourceRest))
    (packSafe : mid.Defined → Safe pack Measure.Set.univ) (afterSafe : mid.Defined → after.Defined) :
    mid.Closes sourceRest residualRest (Code.ret pack) after :=
  ⟨fun safe => Safe.ret (packSafe safe), fun safe =>
    ⟨afterSafe safe, fun point => by
      rw [law_ret _ _ (packSafe safe), SFinite.pure_bind]
      have cells := cells safe
      have selectedSafe := cells.defined (afterSafe safe).cells (selects.placesSafe safe.cells)
      refine (Drawn.entry_map (mid.drawn safe) (after.drawn (afterSafe safe)) kept.env
        (Space.productMap (Hom.identity (space A)) sourceRest.env) point
        (Safe.Meaning.meaning pack (packSafe safe) point, residualRest.env point.2) ?_ fun latent => ?_).symm
      · exact (cells.law (closingResidual_safe pack residualRest (packSafe safe)) point _
            (closingResidual_at pack residualRest (packSafe safe) point) (afterSafe safe).cells
            selectedSafe).trans
          (Cells.law_select selects safe.cells selectedSafe point).symm
      · refine environment_ext (Γ := A :: Γ₁) fun boundVar => ?_
        have through := reads safe boundVar
        rw [Reads.vals_get, Reads.restrict_get] at through
        have readAt := through.sound (closing_safe kept pack residualRest (packSafe safe))
          (joinOf (Γ₀ := B :: Δ₀) mid.latents (latent, point)) _
          (fun inner => closing_at kept pack residualRest (packSafe safe) latent point inner _)
          (after.reads.allSafe (afterSafe safe).reads boundVar)
          (mid.reads.allSafe safe.reads (keptVar sourceRest boundVar))
        exact (after.reads.lookup_env (afterSafe safe).reads _ _ boundVar).symm.trans
          (readAt.trans
            ((mid.reads.lookup_env safe.reads latent point (keptVar sourceRest boundVar)).trans
              (lookup_keptVar sourceRest _ boundVar)))⟩⟩

end Adapting

section ClosingAt

variable {P Θ : Ctx}

def tupleTy : Ctx → Ty
  | [] => .unit
  | T :: P => .product T (tupleTy P)

def tuple : (P : Ctx) → Assignment Δ P → Val Δ (tupleTy P)
  | [], _ => .unit
  | _ :: P, values => .pair (values.get .head) (tuple P (assignmentTail values))

def projections : (P : Ctx) → Val Δ (tupleTy P) → Assignment Δ P
  | [], _ => .nil
  | _ :: P, whole => .cons (.projectFirst whole) (projections P (.projectSecond whole))

def Reads.ofAssignment : (Γ : Ctx) → Assignment (L ++ Δ) Γ → Reads Δ L Γ
  | [], _ => .nil
  | _ :: Γ, values => .cons (values.get .head) (ofAssignment Γ (assignmentTail values))

def choosing (values : Assignment Θ P) (base : Substitution Δ₀ Θ) : Substitution (P ++ Δ₀) Θ :=
  fun boundVar => Sum.elim (fun hole => values.get hole) (fun inner => base inner) (splitVar P boundVar)

def beside (front : Renaming L' L₁) (values : Assignment Θ P) (base : Substitution Δ₀ Θ) :
    Substitution (L' ++ (P ++ Δ₀)) (L₁ ++ Θ) := fun boundVar =>
  Sum.elim (fun latent => .var (inFront (front latent)))
    (fun hole => (choosing values base hole).rename (inBack L₁))
    (splitVar L' boundVar)

def packing (kept : Thin L' L₁) (captured : Assignment (B :: Δ) P) (residualBase : Suffix Δ₀ Δ) :
    Substitution (L' ++ (P ++ Δ₀)) (L₁ ++ B :: Δ) :=
  beside (fun latent => kept.var latent) captured fun boundVar => .var (.tail (residualBase.var boundVar))

def opening (cells : Cells Δ L') :
    Substitution (L' ++ (P ++ Δ₀)) (L' ++ cells.packTy (tupleTy P) :: Δ₀) :=
  beside (fun latent => latent) (projections P (cells.last (.var .head))) fun boundVar => .var (.tail boundVar)


theorem joinOf_split : (L : Ctx) → (point : (environment (L ++ Δ)).Carrier) →
    joinOf (Γ₀ := Δ) L (frontOf (Γ₀ := Δ) L point, backOf (Γ₀ := Δ) L point) = point
  | [], _ => rfl
  | _ :: L, point => by
      show (point.1, joinOf (Γ₀ := Δ) L (frontOf (Γ₀ := Δ) L point.2, backOf (Γ₀ := Δ) L point.2)) = point
      rw [joinOf_split L point.2]
      rfl

theorem Reads.ofAssignment_subst : (Γ : Ctx) → (values : Assignment (L ++ Δ) Γ) → ∀ {ty : Ty} (boundVar : Var Γ ty),
    (Reads.ofAssignment (L := L) (Δ := Δ) Γ values).subst boundVar = values.get boundVar
  | _ :: _, _, _, .head => rfl
  | _ :: Γ, values, _, .tail boundVar => (ofAssignment_subst Γ (assignmentTail values) boundVar).trans (argsTail_get values _)

theorem Reads.ofAssignment_defined : (Γ : Ctx) → (values : Assignment (L ++ Δ) Γ) →
    (∀ {ty : Ty} (boundVar : Var Γ ty), Safe (values.get boundVar) Measure.Set.univ) →
    (Reads.ofAssignment (L := L) (Δ := Δ) Γ values).Defined
  | [], _, _ => trivial
  | _ :: Γ, values, safe => ⟨safe .head, ofAssignment_defined Γ (assignmentTail values) fun boundVar => by
      rw [argsTail_get]
      exact safe (.tail boundVar)⟩

theorem tuple_safe : (P : Ctx) → (values : Assignment Δ P) →
    (∀ {ty : Ty} (boundVar : Var P ty), Safe (values.get boundVar) Measure.Set.univ) →
    Safe (tuple P values) Measure.Set.univ
  | [], _, _ => Safe.unit
  | _ :: P, values, safe => Safe.pair (safe .head) (tuple_safe P (assignmentTail values) fun boundVar => by
      rw [argsTail_get]
      exact safe (.tail boundVar))

theorem projections_safe : (P : Ctx) → (whole : Val Δ (tupleTy P)) → Safe whole Measure.Set.univ →
    ∀ {ty : Ty} (boundVar : Var P ty), Safe ((projections P whole).get boundVar) Measure.Set.univ
  | _ :: _, _, safe, _, .head => Safe.projectFirst safe
  | _ :: P, _, safe, _, .tail boundVar => projections_safe P _ (Safe.projectSecond safe) boundVar

theorem Cells.pack_safe : {L : Ctx} → (cells : Cells Δ L) → cells.Defined → {T : Ty} → {last : Val Δ T} →
    Safe last Measure.Set.univ → Safe (cells.pack last) Measure.Set.univ
  | _, .nil, _, _, _, safe => safe
  | _, .cons _ rest, defined, _, _, safe => Safe.pair defined.1 (pack_safe rest defined.2.2 safe)

theorem Cells.last_safe {Δ'' : Ctx} : {L : Ctx} → (cells : Cells Δ L) → {T : Ty} →
    {packed : Val Δ'' (cells.packTy T)} → Safe packed Measure.Set.univ → Safe (cells.last packed) Measure.Set.univ
  | _, .nil, _, _, safe => safe
  | _, .cons _ rest, _, _, safe => last_safe rest (Safe.projectSecond safe)

theorem Cells.unpack_defined {Δ'' : Ctx} : {L : Ctx} → (cells : Cells Δ L) → cells.Defined → {T : Ty} →
    {packed : Val Δ'' (cells.packTy T)} → Safe packed Measure.Set.univ → (cells.unpack packed).Defined
  | _, .nil, _, _, _, _ => trivial
  | _, .cons _ rest, defined, _, _, safe =>
      ⟨Safe.projectFirst safe, defined.2.1, unpack_defined rest defined.2.2 (Safe.projectSecond safe)⟩

theorem choosing_safe (values : Assignment Θ P) (base : Substitution Δ₀ Θ)
    (valuesSafe : ∀ {ty : Ty} (boundVar : Var P ty), Safe (values.get boundVar) Measure.Set.univ)
    (baseSafe : ∀ {ty : Ty} (boundVar : Var Δ₀ ty), Safe (base boundVar) Measure.Set.univ)
    {ty : Ty} (boundVar : Var (P ++ Δ₀) ty) : Safe (choosing values base boundVar) Measure.Set.univ := by
  unfold choosing
  rcases splitVar_spec P boundVar with ⟨hole, split, _⟩ | ⟨inner, split, _⟩
  · rw [split]
    exact valuesSafe hole
  · rw [split]
    exact baseSafe inner

theorem beside_safe (front : Renaming L' L₁) (values : Assignment Θ P) (base : Substitution Δ₀ Θ)
    (valuesSafe : ∀ {ty : Ty} (boundVar : Var P ty), Safe (values.get boundVar) Measure.Set.univ)
    (baseSafe : ∀ {ty : Ty} (boundVar : Var Δ₀ ty), Safe (base boundVar) Measure.Set.univ)
    {ty : Ty} (boundVar : Var (L' ++ (P ++ Δ₀)) ty) :
    Safe (beside front values base boundVar) Measure.Set.univ := by
  unfold beside
  rcases splitVar_spec L' boundVar with ⟨latent, split, _⟩ | ⟨hole, split, _⟩
  · rw [split]
    exact Safe.var _
  · rw [split]
    exact Safe.rename _ _ (choosing_safe values base valuesSafe baseSafe hole)

theorem opening_safe (cells : Cells (B :: Δ) L') {ty : Ty} (boundVar : Var (L' ++ (P ++ Δ₀)) ty) :
    Safe (opening (P := P) (Δ₀ := Δ₀) cells boundVar) Measure.Set.univ :=
  beside_safe _ _ _ (projections_safe P _ (Cells.last_safe _ (Safe.var _))) (fun _ => Safe.var _) boundVar

theorem projections_at : (P : Ctx) → (whole : Val Θ (tupleTy P)) → (values : Assignment Δ P) →
    (wholeSafe : Safe whole Measure.Set.univ) → (valuesSafe : Safe (tuple P values) Measure.Set.univ) →
    (input : (environment Θ).Carrier) → (point : (environment Δ).Carrier) →
    Safe.Meaning.meaning whole wholeSafe input = Safe.Meaning.meaning (tuple P values) valuesSafe point →
    ∀ {ty : Ty} (boundVar : Var P ty) (safe : Safe ((projections P whole).get boundVar) Measure.Set.univ)
      (safe' : Safe (values.get boundVar) Measure.Set.univ),
      Safe.Meaning.meaning ((projections P whole).get boundVar) safe input =
        Safe.Meaning.meaning (values.get boundVar) safe' point
  | _ :: _, whole, _, wholeSafe, valuesSafe, input, point, same, _, .head, safe, safe' =>
      (Safe.Rules.projectFirst_apply whole safe wholeSafe input).trans ((congrArg Prod.fst same).trans
        (congrArg Prod.fst (Safe.Rules.pair_apply _ _ valuesSafe safe' (Safe.pair_second valuesSafe) point)))
  | _ :: P, whole, values, wholeSafe, valuesSafe, input, point, same, _, .tail boundVar, safe, safe' => by
      have tailSafe : Safe ((assignmentTail values).get boundVar) Measure.Set.univ := by
        rw [argsTail_get]
        exact safe'
      exact (projections_at P _ (assignmentTail values) (Safe.projectSecond wholeSafe) (Safe.pair_second valuesSafe)
        input point ((Safe.Rules.projectSecond_apply whole _ wholeSafe input).trans ((congrArg Prod.snd same).trans
          (congrArg Prod.snd (Safe.Rules.pair_apply _ _ valuesSafe (Safe.pair_first valuesSafe)
            (Safe.pair_second valuesSafe) point)))) boundVar safe tailSafe).trans
          (congrArg (fun meaning => meaning point) (meaning_congr (argsTail_get values boundVar) tailSafe safe'))

theorem Cells.last_at {Δ'' : Ctx} : {L : Ctx} → (cells : Cells Δ L) → {T : Ty} →
    (packed : Val Δ'' (cells.packTy T)) → (last : Val Δ T) → (packedSafe : Safe packed Measure.Set.univ) →
    (lastSafe : Safe last Measure.Set.univ) → (packSafe : Safe (cells.pack last) Measure.Set.univ) →
    (input : (environment Δ'').Carrier) → (point : (environment Δ).Carrier) →
    Safe.Meaning.meaning packed packedSafe input = Safe.Meaning.meaning (cells.pack last) packSafe point →
    ∀ safe : Safe (cells.last packed) Measure.Set.univ,
      Safe.Meaning.meaning (cells.last packed) safe input = Safe.Meaning.meaning last lastSafe point
  | _, .nil, _, _, _, _, _, _, _, _, same, _ => same
  | _, .cons _ rest, _, packed, last, packedSafe, lastSafe, packSafe, input, point, same, safe =>
      last_at rest (.projectSecond packed) last (Safe.projectSecond packedSafe) lastSafe
        (Safe.pair_second packSafe) input point
        ((Safe.Rules.projectSecond_apply packed _ packedSafe input).trans ((congrArg Prod.snd same).trans
          (congrArg Prod.snd (Safe.Rules.pair_apply _ _ packSafe (Safe.pair_first packSafe)
            (Safe.pair_second packSafe) point)))) safe

theorem Cells.unpack_through {σ : Substitution Δ' Δ} : {L : Ctx} → (cells : Cells Δ L) → {T : Ty} →
    (last : Val Δ T) → (packed : Val Δ' (cells.packTy T)) →
    cancel (packed.subst σ) = cancel (cells.pack last) → Cells.Through σ (cells.unpack packed) cells
  | _, .nil, _, _, _, _ => .nil
  | _, .cons ⟨_, _, _, _place, _⟩ rest, _, last, packed, same =>
      .cons (Through.reduce (congrArg takeFirst same))
        (unpack_through rest last (.projectSecond packed) (congrArg takeSecond same))

theorem choosing_opening (cells : Cells (B :: Δ) L') (captured : Assignment (B :: Δ) P)
    (residualBase : Suffix Δ₀ Δ) (packSafe : Safe (cells.pack (tuple P captured)) Measure.Set.univ)
    (tupleSafe : Safe (tuple P captured) Measure.Set.univ) (point : (environment (B :: Δ)).Carrier)
    {ty : Ty} (boundVar : Var (P ++ Δ₀) ty) :
    ∀ (safe : Safe (choosing (projections P (cells.last (.var .head)))
        (fun inner => .var (.tail inner)) boundVar) Measure.Set.univ)
      (safe' : Safe (choosing captured (fun inner => .var (.tail (residualBase.var inner))) boundVar)
        Measure.Set.univ),
      Safe.Meaning.meaning _ safe
          ((Safe.Meaning.meaning (cells.pack (tuple P captured)) packSafe point, residualBase.env point.2) :
            (environment (cells.packTy (tupleTy P) :: Δ₀)).Carrier) =
        Safe.Meaning.meaning _ safe' point := by
  unfold choosing
  rcases splitVar_spec P boundVar with ⟨hole, split, at_⟩ | ⟨inner, split, at_⟩
  · subst at_
    rw [split]
    intro safe safe'
    exact projections_at P _ captured (Cells.last_safe cells (Safe.var _)) tupleSafe _ point
      (Cells.last_at cells (.var .head) (tuple P captured) (Safe.var _) tupleSafe packSafe _ point
        (Safe.Values.var_apply _ _ _) _) hole safe safe'
  · subst at_
    rw [split]
    intro safe safe'
    exact (Safe.Values.var_apply (.tail inner) safe _).trans
      ((Suffix.lookup_env residualBase inner point.2).symm.trans
        (Safe.Values.var_apply (.tail (residualBase.var inner)) safe' point).symm)

theorem opening_packing (kept : Thin L' L₁) (cells : Cells (B :: Δ) L') (captured : Assignment (B :: Δ) P)
    (residualBase : Suffix Δ₀ Δ) (packSafe : Safe (cells.pack (tuple P captured)) Measure.Set.univ)
    (tupleSafe : Safe (tuple P captured) Measure.Set.univ)
    (capturedSafe : ∀ {ty : Ty} (boundVar : Var P ty), Safe (captured.get boundVar) Measure.Set.univ)
    (latent : (environment L₁).Carrier) (point : (environment (B :: Δ)).Carrier)
    {ty : Ty} (boundVar : Var (L' ++ (P ++ Δ₀)) ty) :
    ∀ (safe : Safe (opening (P := P) (Δ₀ := Δ₀) cells boundVar) Measure.Set.univ)
      (safe' : Safe (packing kept captured residualBase boundVar) Measure.Set.univ),
      Safe.Meaning.meaning _ safe
          (joinOf (Γ₀ := cells.packTy (tupleTy P) :: Δ₀) L'
            (kept.env latent, (Safe.Meaning.meaning (cells.pack (tuple P captured)) packSafe point,
              residualBase.env point.2))) =
        Safe.Meaning.meaning _ safe' (joinOf (Γ₀ := B :: Δ) L₁ (latent, point)) := by
  unfold opening packing beside
  rcases splitVar_spec L' boundVar with ⟨front, split, at_⟩ | ⟨hole, split, at_⟩
  · subst at_
    rw [split]
    intro safe safe'
    exact (Safe.Values.var_apply _ _ _).trans ((lookup_front L' _ _ front).trans
      ((Thin.lookup_env kept front latent).symm.trans
        ((lookup_front L₁ latent point (kept.var front)).symm.trans
          (Safe.Values.var_apply (inFront (kept.var front)) safe' _).symm)))
  · subst at_
    rw [split]
    intro safe safe'
    exact (Safe.Meaning.rename_at _
        (choosing_safe _ _ (projections_safe P _ (Cells.last_safe cells (Safe.var _))) (fun _ => Safe.var _) hole)
        (inBack L') safe _ _ fun inner => lookup_back L' _ _ inner).trans
      ((choosing_opening cells captured residualBase packSafe tupleSafe point hole _
          (choosing_safe _ _ capturedSafe (fun _ => Safe.var _) hole)).trans
        (Safe.Meaning.rename_at _ (choosing_safe _ _ capturedSafe (fun _ => Safe.var _) hole)
          (inBack L₁) safe' _ point fun inner => lookup_back L₁ latent point inner).symm)

theorem opening_closing (kept : Thin L' L₁) (cells : Cells (B :: Δ) L') (captured : Assignment (B :: Δ) P)
    (residualBase : Suffix Δ₀ Δ) (cellsSafe : cells.Defined)
    (capturedSafe : ∀ {ty : Ty} (boundVar : Var P ty), Safe (captured.get boundVar) Measure.Set.univ)
    {ty : Ty} (boundVar : Var (L' ++ (P ++ Δ₀)) ty) :
    Through (closing kept (cells.pack (tuple P captured)) residualBase)
      (opening (P := P) (Δ₀ := Δ₀) cells boundVar) (packing kept captured residualBase boundVar) :=
  fun substituted packingSafe input => by
  have tupleSafe := tuple_safe P captured capturedSafe
  have packSafe := Cells.pack_safe cells cellsSafe tupleSafe
  obtain ⟨latent, point, rfl⟩ : ∃ latent point, joinOf (Γ₀ := B :: Δ) L₁ (latent, point) = input :=
    ⟨_, _, joinOf_split L₁ input⟩
  have openingSafe := beside_safe (fun latent => latent) (projections P (cells.last (.var .head)))
    (fun inner => .var (.tail inner)) (projections_safe P _ (Cells.last_safe cells (Safe.var _)))
    (fun _ => Safe.var _) boundVar
  exact (Safe.Meaning.subst_at _ openingSafe _ (closing_safe kept _ residualBase packSafe) substituted _ _
      (fun inner => closing_at kept _ residualBase packSafe latent point inner _)).trans
    (opening_packing kept cells captured residualBase packSafe tupleSafe capturedSafe latent point boundVar
      openingSafe packingSafe)

theorem _root_.RePPL.Inference.Marginal.Frame.Frame.Closes.packAt {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ}
    {b₁ : Frame (B :: Δ) (A :: Γ)} {cells' : Cells (B :: Δ) L'} (kept : Thin L' b₁.latents)
    (selected : Cells.Selected kept b₁.cells cells') (keptSafe : b₁.Defined → cells'.Defined)
    (captured : Assignment (B :: Δ) P) (body : Assignment (L' ++ (P ++ Δ₀)) (A :: Γ₀))
    (capturedSafe : b₁.Defined → ∀ {ty : Ty} (boundVar : Var P ty),
      Safe (captured.get boundVar) Measure.Set.univ)
    (bodySafe : b₁.Defined → ∀ {ty : Ty} (boundVar : Var (A :: Γ₀) ty),
      Safe (body.get boundVar) Measure.Set.univ)
    (captures : b₁.Defined → Through.each (packing kept captured residualBase) body
      (restrict (Reads.vals _ b₁.reads) sourceBase)) :
    b₁.Closes sourceBase residualBase (Code.ret (cells'.pack (tuple P captured)))
      ⟨L', cells'.unpack (.var .head),
        Reads.ofAssignment (L := L') _ (body.subst (opening cells'))⟩ := by
  have openingSafe : ∀ {ty : Ty} (boundVar : Var (L' ++ (P ++ Δ₀)) ty),
      Safe (opening (P := P) (Δ₀ := Δ₀) cells' boundVar) Measure.Set.univ :=
    fun boundVar => beside_safe _ _ _ (projections_safe P _ (Cells.last_safe _ (Safe.var _)))
      (fun _ => Safe.var _) boundVar
  refine .pack kept selected (fun _ => Cells.unpack_through _ (tuple P captured) _ rfl)
    (fun safe₁ {_} boundVar => ?_)
    (fun safe₁ => Cells.pack_safe _ (keptSafe safe₁)
      (tuple_safe P captured fun boundVar => capturedSafe safe₁ boundVar))
    (fun safe₁ => ⟨Cells.unpack_defined _ (keptSafe safe₁) (Safe.var _),
      Reads.ofAssignment_defined _ _ fun boundVar => by
        rw [Assignment.get_subst]
        exact Safe.subst _ _ openingSafe (bodySafe safe₁ boundVar)⟩)
  have capturedSafe : ∀ {ty : Ty} (boundVar : Var P ty), Safe (captured.get boundVar) Measure.Set.univ :=
    fun boundVar => capturedSafe safe₁ boundVar
  have tupleSafe := tuple_safe P captured capturedSafe
  have packingSafe : ∀ {ty : Ty} (boundVar : Var (L' ++ (P ++ Δ₀)) ty),
      Safe (packing kept captured residualBase boundVar) Measure.Set.univ :=
    fun boundVar => beside_safe _ _ _ capturedSafe (fun _ => Safe.var _) boundVar
  have cellsSafe := keptSafe safe₁
  have read := Through.subst
    (closing_safe kept _ residualBase (Cells.pack_safe _ cellsSafe tupleSafe)) openingSafe packingSafe
    (fun inner => opening_closing kept _ captured residualBase cellsSafe capturedSafe inner)
    (bodySafe safe₁ boundVar) (captures safe₁ boundVar)
  rw [Reads.vals_get, Reads.ofAssignment_subst, Assignment.get_subst]
  exact read

end ClosingAt

section Capture

theorem splitVar_inFront : {L : Ctx} → {ty : Ty} → (boundVar : Var L ty) →
    splitVar L (inFront (Δ := Δ) boundVar) = .inl boundVar
  | _, _, .head => rfl
  | _ :: L, _, .tail boundVar => by
      show Sum.map _ _ (splitVar L (inFront (Δ := Δ) boundVar)) = _
      rw [splitVar_inFront boundVar]
      rfl

theorem splitVar_inBack : (L : Ctx) → {ty : Ty} → (boundVar : Var Δ ty) →
    splitVar L (inBack L boundVar) = .inr boundVar
  | [], _, _ => rfl
  | _ :: L, _, boundVar => by
      show Sum.map _ _ (splitVar L (inBack L boundVar)) = _
      rw [splitVar_inBack L boundVar]
      rfl

theorem underFront_inFront {Δ'' : Ctx} (rename : Renaming Δ Δ'') : {L : Ctx} → {ty : Ty} →
    (boundVar : Var L ty) →
    Append.underFront rename L (inFront (Δ := Δ) boundVar) = inFront (Δ := Δ'') boundVar
  | _, _, .head => rfl
  | _, _, .tail boundVar => congrArg Var.tail (underFront_inFront rename boundVar)

theorem underFront_inBack {Δ'' : Ctx} (rename : Renaming Δ Δ'') : (L : Ctx) → {ty : Ty} →
    (boundVar : Var Δ ty) → Append.underFront rename L (inBack L boundVar) = inBack L (rename boundVar)
  | [], _, _ => rfl
  | _ :: L, _, boundVar => congrArg Var.tail (underFront_inBack rename L boundVar)

def widen (L : Ctx) : Renaming (L ++ Δ) (L ++ (Δ ++ Δ₀)) :=
  Append.underFront (fun boundVar => inFront (Δ := Δ₀) boundVar) L

def capturedReads (sourceBase : Suffix Γ₀ Γ) (b₁ : Frame (B :: Δ) (A :: Γ)) :
    Assignment (b₁.latents ++ ((B :: Δ) ++ Δ₀)) (A :: Γ₀) :=
  .base fun boundVar => (b₁.reads.subst (keptVar sourceBase boundVar)).rename (widen (Δ₀ := Δ₀) b₁.latents)

theorem packing_widen (residualBase : Suffix Δ₀ Δ) (L₁ : Ctx) {ty : Ty} (boundVar : Var (L₁ ++ B :: Δ) ty) :
    packing (Thin.id L₁) (Assignment.id (context := B :: Δ)) residualBase
      (widen (Δ₀ := Δ₀) L₁ boundVar) = .var boundVar := by
  unfold widen
  rcases splitVar_spec L₁ boundVar with ⟨front, _, rfl⟩ | ⟨back, _, rfl⟩
  · rw [underFront_inFront]
    unfold packing beside
    rw [splitVar_inFront]
    exact congrArg (fun inner => Phrase.var (inFront inner)) (Thin.var_id L₁ front)
  · rw [underFront_inBack]
    unfold packing beside
    rw [splitVar_inBack]
    show (choosing _ _ (inFront back)).rename (inBack L₁) = _
    unfold choosing
    rw [splitVar_inFront]
    rfl

theorem capturedReads_captures (sourceBase : Suffix Γ₀ Γ) (residualBase : Suffix Δ₀ Δ)
    (b₁ : Frame (B :: Δ) (A :: Γ)) :
    Through.each (packing (Thin.id _) Assignment.id residualBase) (capturedReads sourceBase b₁)
      (restrict (Reads.vals _ b₁.reads) sourceBase) := fun boundVar => by
  refine Through.ofEq ?_
  rw [Reads.restrict_get]
  show ((b₁.reads.subst (keptVar sourceBase boundVar)).rename _).subst _ = _
  have identity : @Eq (Substitution (b₁.latents ++ B :: Δ) (b₁.latents ++ B :: Δ))
      (Substitution.preRename (widen (Δ := B :: Δ) (Δ₀ := Δ₀) b₁.latents)
        (packing (Thin.id b₁.latents) (Assignment.id (context := B :: Δ)) residualBase))
      Substitution.id := by
    funext ty inner
    exact packing_widen residualBase b₁.latents inner
  rw [Phrase.subst_rename, identity, Phrase.subst_id]

theorem _root_.RePPL.Inference.Marginal.Frame.Frame.Closes.capture {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ}
    {b₁ : Frame (B :: Δ) (A :: Γ)} :
    b₁.Closes sourceBase residualBase (Code.ret (b₁.cells.pack (tuple (B :: Δ) Assignment.id)))
      ⟨b₁.latents, b₁.cells.unpack (.var .head),
        Reads.ofAssignment _ ((capturedReads sourceBase b₁).subst (opening (P := B :: Δ) b₁.cells))⟩ :=
  .packAt (Thin.id _) (Cells.selected_id _) (fun safe₁ => safe₁.cells) Assignment.id
    (capturedReads sourceBase b₁) (fun _ {_} _ => Safe.var _)
    (fun safe₁ {_} _ => Safe.rename _ _ (b₁.reads.allSafe safe₁.reads _))
    (fun _ => capturedReads_captures sourceBase residualBase b₁)

end Capture

section CaptureLocal

def localFront : {Δ : Ctx} → Suffix Δ₀ Δ → Ctx
  | _, .refl => []
  | _, @Suffix.cons _ _ A ending => A :: localFront ending
termination_by structural _ ending => ending

def localVar : {Δ : Ctx} → (ending : Suffix Δ₀ Δ) → Renaming (localFront ending) Δ
  | _, .refl, _, boundVar => nomatch boundVar
  | _, @Suffix.cons _ _ A ending, _, boundVar =>
      match (boundVar : Var (A :: localFront ending) _) with
      | .head => .head
      | .tail boundVar => .tail (localVar ending boundVar)
termination_by structural _ ending => ending

def localSplit : {Δ : Ctx} → (ending : Suffix Δ₀ Δ) → Renaming Δ (localFront ending ++ Δ₀)
  | _, .refl, _, boundVar => boundVar
  | _, .cons _, _, .head => .head
  | _, .cons ending, _, .tail boundVar => .tail (localSplit ending boundVar)
termination_by structural _ ending => ending

def localHole (ending : Suffix Δ₀ Δ) : Renaming (B :: localFront ending) (B :: Δ)
  | _, .head => .head
  | _, .tail hole => .tail (localVar ending hole)

def localVars (ending : Suffix Δ₀ Δ) : Assignment (B :: Δ) (B :: localFront ending) :=
  .base fun hole => .var (localHole ending hole)

def localWiden (ending : Suffix Δ₀ Δ) : Renaming (B :: Δ) ((B :: localFront ending) ++ Δ₀)
  | _, .head => .head
  | _, .tail boundVar => .tail (localSplit ending boundVar)

def widenLocal (ending : Suffix Δ₀ Δ) (L : Ctx) :
    Renaming (L ++ B :: Δ) (L ++ ((B :: localFront ending) ++ Δ₀)) :=
  Append.underFront (localWiden (B := B) ending) L

theorem localSplit_elim : {Δ : Ctx} → (ending : Suffix Δ₀ Δ) → ∀ {ty : Ty} (boundVar : Var Δ ty),
    Sum.elim (localVar ending) ending.var (splitVar (localFront ending) (localSplit ending boundVar)) =
      boundVar
  | _, .refl, _, _ => rfl
  | _, .cons _, _, .head => rfl
  | _, .cons ending, _, .tail boundVar => by
      have inner := localSplit_elim ending boundVar
      show Sum.elim _ _ (Sum.map _ _ (splitVar (localFront ending) (localSplit ending boundVar))) = _
      revert inner
      cases splitVar (localFront ending) (localSplit ending boundVar) with
      | inl hole => intro inner; exact congrArg Var.tail inner
      | inr base => intro inner; exact congrArg Var.tail inner

theorem choosing_local (ending : Suffix Δ₀ Δ) : ∀ {ty : Ty} (boundVar : Var (B :: Δ) ty),
    choosing (localVars (B := B) ending) (fun inner => .var (.tail (ending.var inner)))
      (localWiden ending boundVar) = .var boundVar
  | _, .head => rfl
  | _, .tail boundVar => by
      have inner := localSplit_elim ending boundVar
      unfold choosing
      show Sum.elim _ _ (Sum.map _ _ (splitVar (localFront ending) (localSplit ending boundVar))) = _
      revert inner
      cases splitVar (localFront ending) (localSplit ending boundVar) with
      | inl hole => intro inner; exact congrArg (fun image => Phrase.var (Var.tail image)) inner
      | inr base => intro inner; exact congrArg (fun image => Phrase.var (Var.tail image)) inner

theorem packing_widenLocal (ending : Suffix Δ₀ Δ) (L₁ : Ctx) {ty : Ty}
    (boundVar : Var (L₁ ++ B :: Δ) ty) :
    packing (Thin.id L₁) (localVars (B := B) ending) ending (widenLocal ending L₁ boundVar) =
      .var boundVar := by
  unfold widenLocal
  rcases splitVar_spec L₁ boundVar with ⟨front, _, rfl⟩ | ⟨back, _, rfl⟩
  · rw [underFront_inFront]
    unfold packing beside
    rw [splitVar_inFront]
    exact congrArg (fun inner => Phrase.var (inFront inner)) (Thin.var_id L₁ front)
  · rw [underFront_inBack]
    unfold packing beside
    rw [splitVar_inBack]
    show (choosing _ _ (localWiden ending back)).rename (inBack L₁) = _
    rw [choosing_local]
    rfl

def localReads (sourceBase : Suffix Γ₀ Γ) (residualBase : Suffix Δ₀ Δ) (b₁ : Frame (B :: Δ) (A :: Γ)) :
    Assignment (b₁.latents ++ ((B :: localFront residualBase) ++ Δ₀)) (A :: Γ₀) :=
  .base fun boundVar => (b₁.reads.subst (keptVar sourceBase boundVar)).rename (widenLocal residualBase b₁.latents)

theorem localReads_captures (sourceBase : Suffix Γ₀ Γ) (residualBase : Suffix Δ₀ Δ)
    (b₁ : Frame (B :: Δ) (A :: Γ)) :
    Through.each (packing (Thin.id _) (localVars residualBase) residualBase) (localReads sourceBase residualBase b₁)
      (restrict (Reads.vals _ b₁.reads) sourceBase) := fun boundVar => by
  refine Through.ofEq ?_
  rw [Reads.restrict_get]
  show ((b₁.reads.subst (keptVar sourceBase boundVar)).rename _).subst _ = _
  have identity : @Eq (Substitution (b₁.latents ++ B :: Δ) (b₁.latents ++ B :: Δ))
      (Substitution.preRename (widenLocal (B := B) residualBase b₁.latents)
        (packing (Thin.id b₁.latents) (localVars (B := B) residualBase) residualBase))
      Substitution.id := by
    funext ty inner
    exact packing_widenLocal residualBase b₁.latents inner
  rw [Phrase.subst_rename, identity, Phrase.subst_id]

theorem _root_.RePPL.Inference.Marginal.Frame.Frame.Closes.captureLocal {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ}
    {b₁ : Frame (B :: Δ) (A :: Γ)} :
    b₁.Closes sourceBase residualBase
      (Code.ret (b₁.cells.pack (tuple (B :: localFront residualBase) (localVars residualBase))))
      ⟨b₁.latents, b₁.cells.unpack (.var .head),
        Reads.ofAssignment _ ((localReads sourceBase residualBase b₁).subst
          (opening (P := B :: localFront residualBase) b₁.cells))⟩ :=
  .packAt (Thin.id _) (Cells.selected_id _) (fun safe₁ => safe₁.cells) (localVars residualBase)
    (localReads sourceBase residualBase b₁)
    (fun _ {_} _ => Safe.var _)
    (fun safe₁ {_} _ => Safe.rename _ _ (b₁.reads.allSafe safe₁.reads _))
    (fun _ => localReads_captures sourceBase residualBase b₁)

end CaptureLocal

end RePPL.Inference.Marginal.Frame.Close
