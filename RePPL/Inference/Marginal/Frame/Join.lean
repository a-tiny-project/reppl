module

import RePPL.Ch.Surface
public import RePPL.Inference.Marginal.Frame.Case
public import RePPL.Inference.Marginal.Frame.Close

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.Join

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append RePPL.Inference.Marginal.Frame.Close
open RePPL.Inference.Marginal.Frame.Loop

variable {Γ Γ₀ Δ Δ₀ L : Ctx} {A B B₁ B₂ C C' S T : Ty} {g h₁ h₂ : Grade}

def armBack (L : Ctx) : Renaming (B :: Δ) (B :: (L ++ S :: Δ))
  | _, .head => .head
  | _, .tail boundVar => .tail (inBack L (.tail boundVar))

def arm (L : Ctx) : Renaming (L ++ B :: Δ) (B :: (L ++ S :: Δ)) := fun boundVar =>
  Sum.elim (fun latent => .tail (inFront latent)) (armBack (S := S) L) (splitVar L boundVar)

def tag (L : Ctx) (first : Val (L ++ B₁ :: Δ) T) (second : Val (L ++ B₂ :: Δ) T) :
    Val (L ++ .sum B₁ B₂ :: Δ) T :=
  let choice : Val (L ++ .sum B₁ B₂ :: Δ) (.sum B₁ B₂) := .var (inBack L .head)
  ch%
    match choice with
    | inl left => first.rename (arm L)
    | inr right => second.rename (arm L)

def skip (L : Ctx) : Renaming (L ++ Δ) (L ++ S :: Δ) :=
  underFront (fun boundVar => .tail boundVar) L

def unskip (L : Ctx) : PartialRenaming (L ++ S :: Δ) (L ++ Δ) :=
  underFrontPartial dropHead L

theorem skip_unskip : (L : Ctx) → ∀ {ty : Ty} (boundVar : Var (L ++ S :: Δ) ty) (image : Var (L ++ Δ) ty),
    unskip L boundVar = some image → skip (S := S) L image = boundVar
  | [], _, .head, _, found => nomatch found
  | [], _, .tail _, _, found => by
      cases found
      rfl
  | _ :: _, _, .head, _, found => by
      cases found
      rfl
  | _ :: L, _, .tail boundVar, image, found => by
      revert found
      show (unskip L boundVar).map Var.tail = some image → _
      cases at_ : unskip (S := S) (Δ := Δ) L boundVar with
      | none => intro found; cases found
      | some inner =>
          intro found
          cases found
          exact congrArg Var.tail (skip_unskip L boundVar inner at_)

abbrev inFirst : Val (B₁ :: Δ) (.sum B₁ B₂) := ch% first ⊢ inl first

abbrev inSecond : Val (B₂ :: Δ) (.sum B₁ B₂) := ch% second ⊢ inr second

inductive Joins (L : Ctx) : Val (L ++ .sum B₁ B₂ :: Δ) T → Val (L ++ B₁ :: Δ) T → Val (L ++ B₂ :: Δ) T → Prop
  | tagged (first : Val (L ++ B₁ :: Δ) T) (second : Val (L ++ B₂ :: Δ) T) :
      Joins L (tag L first second) first second
  | plain (value : Val (L ++ Δ) T) (safe : Safe value Measure.Set.univ) :
      Joins L (value.rename (skip L)) (value.rename (skip L)) (value.rename (skip L))

inductive Cells.Joins : {L : Ctx} → Cells (.sum B₁ B₂ :: Δ) L → Cells (B₁ :: Δ) L → Cells (B₂ :: Δ) L → Prop
  | nil : Cells.Joins .nil .nil .nil
  | cons {V : Ty} {L : Ctx} {stat param : Ty} {family : DrawFamily stat V}
      {place : Val (.sum B₁ B₂ :: Δ) param} {first : Val (B₁ :: Δ) param} {second : Val (B₂ :: Δ) param}
      {statistic : Val (param :: L) stat} {rest : Cells (.sum B₁ B₂ :: Δ) L}
      {rest₁ : Cells (B₁ :: Δ) L} {rest₂ : Cells (B₂ :: Δ) L} :
      Join.Joins [] place first second → Cells.Joins rest rest₁ rest₂ →
        Cells.Joins (.cons ⟨stat, family, param, place, statistic⟩ rest)
          (.cons ⟨stat, family, param, first, statistic⟩ rest₁)
          (.cons ⟨stat, family, param, second, statistic⟩ rest₂)

theorem Joins.kept {value : Val (L ++ Δ) T} {first : Val (L ++ B₁ :: Δ) T} {second : Val (L ++ B₂ :: Δ) T}
    (foundFirst : PartialRenaming.renameOption first (unskip L) = some value)
    (foundSecond : PartialRenaming.renameOption second (unskip L) = some value)
    (safe : Safe value Measure.Set.univ) : Joins L (value.rename (skip L)) first second := by
  have one := PartialRenaming.rename_of_renameOption first (unskip L) (skip L) (skip_unskip L) foundFirst
  have other := PartialRenaming.rename_of_renameOption second (unskip L) (skip L) (skip_unskip L) foundSecond
  subst one
  subst other
  exact .plain value safe

theorem lookup_arm (L : Ctx) (payload : (space B).Carrier) (tagged : (space S).Carrier)
    (latent : (environment L).Carrier) (rest : (environment Δ).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (L ++ B :: Δ) ty),
      Space.Types.lookup (arm (S := S) L boundVar)
          ((payload, joinOf (Γ₀ := S :: Δ) L (latent, (tagged, rest))) :
            (environment (B :: (L ++ S :: Δ))).Carrier) =
        Space.Types.lookup boundVar (joinOf (Γ₀ := B :: Δ) L (latent, (payload, rest))) := by
  intro ty boundVar
  unfold arm
  rcases splitVar_spec L boundVar with ⟨front, split, at_⟩ | ⟨back, split, at_⟩
  · subst at_
    rw [split]
    exact (lookup_front L latent _ front).trans (lookup_front L latent _ front).symm
  · subst at_
    rw [split]
    cases back with
    | head =>
        exact (lookup_back (Δ := B :: Δ) L latent (payload, rest) .head).symm
    | tail boundVar =>
        show Space.Types.lookup (inBack (Δ := S :: Δ) L (.tail boundVar))
            (joinOf (Γ₀ := S :: Δ) L (latent, (tagged, rest))) =
          Space.Types.lookup (inBack (Δ := B :: Δ) L (.tail boundVar))
            (joinOf (Γ₀ := B :: Δ) L (latent, (payload, rest)))
        rw [lookup_back, lookup_back]
        rfl

theorem inFirst_at (safe : Safe (inFirst (Δ := Δ) (B₁ := B₁) (B₂ := B₂)) Measure.Set.univ)
    (point : (environment (B₁ :: Δ)).Carrier) :
    Safe.Meaning.meaning inFirst safe point = (Sum.inl point.1 : (space (.sum B₁ B₂)).Carrier) :=
  (Safe.Rules.inl_apply _ safe (Safe.var _) point).trans (congrArg Sum.inl (Safe.Values.var_apply _ _ _))

theorem inSecond_at (safe : Safe (inSecond (Δ := Δ) (B₁ := B₁) (B₂ := B₂)) Measure.Set.univ)
    (point : (environment (B₂ :: Δ)).Carrier) :
    Safe.Meaning.meaning inSecond safe point = (Sum.inr point.1 : (space (.sum B₁ B₂)).Carrier) :=
  (Safe.Rules.inr_apply _ safe (Safe.var _) point).trans (congrArg Sum.inr (Safe.Values.var_apply _ _ _))

theorem Joins.safe {a : Val (L ++ .sum B₁ B₂ :: Δ) T} {first : Val (L ++ B₁ :: Δ) T}
    {second : Val (L ++ B₂ :: Δ) T} (joins : Joins L a first second)
    (firstSafe : Safe first Measure.Set.univ) (secondSafe : Safe second Measure.Set.univ) :
    Safe a Measure.Set.univ := by
  cases joins with
  | tagged => exact Safe.valueSumCases (Safe.var _) (Safe.rename _ _ firstSafe) (Safe.rename _ _ secondSafe)
  | plain value valueSafe => exact Safe.rename _ _ valueSafe

theorem Joins.first_at {a : Val (L ++ .sum B₁ B₂ :: Δ) T} {first : Val (L ++ B₁ :: Δ) T}
    {second : Val (L ++ B₂ :: Δ) T} (joins : Joins L a first second)
    (aSafe : Safe a Measure.Set.univ) (firstSafe : Safe first Measure.Set.univ)
    (secondSafe : Safe second Measure.Set.univ) (latent : (environment L).Carrier)
    (payload : (space B₁).Carrier) (rest : (environment Δ).Carrier) :
    Safe.Meaning.meaning a aSafe (joinOf (Γ₀ := .sum B₁ B₂ :: Δ) L
        (latent, ((Sum.inl payload, rest) : (environment (.sum B₁ B₂ :: Δ)).Carrier))) =
      Safe.Meaning.meaning first firstSafe (joinOf (Γ₀ := B₁ :: Δ) L (latent, (payload, rest))) := by
  cases joins with
  | tagged =>
      refine (Safe.Values.valueSumCases_apply _ _ _ aSafe (Safe.var _) (Safe.rename _ _ firstSafe)
        (Safe.rename _ _ secondSafe) _).trans ?_
      rw [Space.Operations.sumCases_apply, Safe.Values.var_apply, lookup_back L latent _ .head]
      exact Safe.Meaning.rename_at _ firstSafe _ _ _ _ (lookup_arm L payload _ latent rest)
  | plain value valueSafe =>
      exact (Safe.Meaning.rename_at value valueSafe _ aSafe _ _
        (lookup_underFront (fun boundVar => .tail boundVar)
          ((Sum.inl payload, rest) : (environment (.sum B₁ B₂ :: Δ)).Carrier) rest (fun _ => rfl) L latent)).trans
        (Safe.Meaning.rename_at value valueSafe _ firstSafe _ _
          (lookup_underFront (fun boundVar => .tail boundVar)
            ((payload, rest) : (environment (B₁ :: Δ)).Carrier) rest (fun _ => rfl) L latent)).symm

theorem Joins.second_at {a : Val (L ++ .sum B₁ B₂ :: Δ) T} {first : Val (L ++ B₁ :: Δ) T}
    {second : Val (L ++ B₂ :: Δ) T} (joins : Joins L a first second)
    (aSafe : Safe a Measure.Set.univ) (firstSafe : Safe first Measure.Set.univ)
    (secondSafe : Safe second Measure.Set.univ) (latent : (environment L).Carrier)
    (payload : (space B₂).Carrier) (rest : (environment Δ).Carrier) :
    Safe.Meaning.meaning a aSafe (joinOf (Γ₀ := .sum B₁ B₂ :: Δ) L
        (latent, ((Sum.inr payload, rest) : (environment (.sum B₁ B₂ :: Δ)).Carrier))) =
      Safe.Meaning.meaning second secondSafe (joinOf (Γ₀ := B₂ :: Δ) L (latent, (payload, rest))) := by
  cases joins with
  | tagged =>
      refine (Safe.Values.valueSumCases_apply _ _ _ aSafe (Safe.var _) (Safe.rename _ _ firstSafe)
        (Safe.rename _ _ secondSafe) _).trans ?_
      rw [Space.Operations.sumCases_apply, Safe.Values.var_apply, lookup_back L latent _ .head]
      exact Safe.Meaning.rename_at _ secondSafe _ _ _ _ (lookup_arm L payload _ latent rest)
  | plain value valueSafe =>
      exact (Safe.Meaning.rename_at value valueSafe _ aSafe _ _
        (lookup_underFront (fun boundVar => .tail boundVar)
          ((Sum.inr payload, rest) : (environment (.sum B₁ B₂ :: Δ)).Carrier) rest (fun _ => rfl) L latent)).trans
        (Safe.Meaning.rename_at value valueSafe _ secondSafe _ _
          (lookup_underFront (fun boundVar => .tail boundVar)
            ((payload, rest) : (environment (B₂ :: Δ)).Carrier) rest (fun _ => rfl) L latent)).symm

theorem Joins.first {a : Val (L ++ .sum B₁ B₂ :: Δ) T} {first : Val (L ++ B₁ :: Δ) T}
    {second : Val (L ++ B₂ :: Δ) T} (joins : Joins L a first second)
    (secondSafe : Safe second Measure.Set.univ) :
    Close.Through (closing (Thin.id _) (inFirst (B₂ := B₂)) .refl) a first := fun substituted firstSafe input => by
  have aSafe := joins.safe firstSafe secondSafe
  have packSafe : Safe (inFirst (Δ := Δ) (B₁ := B₁) (B₂ := B₂)) Measure.Set.univ := Safe.inl (Safe.var _)
  rw [← joinOf_split L input]
  refine (Safe.Meaning.subst_at a aSafe _ (closing_safe (Thin.id _) _ .refl packSafe) substituted _ _
    fun boundVar => closing_at (Thin.id _) _ .refl packSafe (frontOf (Γ₀ := B₁ :: Δ) L input)
      (backOf (Γ₀ := B₁ :: Δ) L input) boundVar _).trans ?_
  rw [Thin.env_id, inFirst_at]
  exact joins.first_at aSafe firstSafe secondSafe _ _ _

theorem Joins.second {a : Val (L ++ .sum B₁ B₂ :: Δ) T} {first : Val (L ++ B₁ :: Δ) T}
    {second : Val (L ++ B₂ :: Δ) T} (joins : Joins L a first second)
    (firstSafe : Safe first Measure.Set.univ) :
    Close.Through (closing (Thin.id _) (inSecond (B₁ := B₁)) .refl) a second := fun substituted secondSafe input => by
  have aSafe := joins.safe firstSafe secondSafe
  have packSafe : Safe (inSecond (Δ := Δ) (B₁ := B₁) (B₂ := B₂)) Measure.Set.univ := Safe.inr (Safe.var _)
  rw [← joinOf_split L input]
  refine (Safe.Meaning.subst_at a aSafe _ (closing_safe (Thin.id _) _ .refl packSafe) substituted _ _
    fun boundVar => closing_at (Thin.id _) _ .refl packSafe (frontOf (Γ₀ := B₂ :: Δ) L input)
      (backOf (Γ₀ := B₂ :: Δ) L input) boundVar _).trans ?_
  rw [Thin.env_id, inSecond_at]
  exact joins.second_at aSafe firstSafe secondSafe _ _ _

theorem Joins.firstPlace {a : Val (.sum B₁ B₂ :: Δ) T} {first : Val (B₁ :: Δ) T}
    {second : Val (B₂ :: Δ) T} (joins : Joins [] a first second)
    (secondSafe : Safe second Measure.Set.univ) :
    Close.Through (closingResidual (inFirst (B₂ := B₂)) .refl) a first := fun substituted firstSafe input => by
  have aSafe := joins.safe firstSafe secondSafe
  have packSafe : Safe (inFirst (Δ := Δ) (B₁ := B₁) (B₂ := B₂)) Measure.Set.univ := Safe.inl (Safe.var _)
  refine (Safe.Meaning.subst_at a aSafe _ (closingResidual_safe _ .refl packSafe) substituted input _
    (closingResidual_at _ .refl packSafe input)).trans ?_
  rw [inFirst_at]
  exact joins.first_at (L := []) aSafe firstSafe secondSafe () _ _

theorem Joins.secondPlace {a : Val (.sum B₁ B₂ :: Δ) T} {first : Val (B₁ :: Δ) T}
    {second : Val (B₂ :: Δ) T} (joins : Joins [] a first second)
    (firstSafe : Safe first Measure.Set.univ) :
    Close.Through (closingResidual (inSecond (B₁ := B₁)) .refl) a second := fun substituted secondSafe input => by
  have aSafe := joins.safe firstSafe secondSafe
  have packSafe : Safe (inSecond (Δ := Δ) (B₁ := B₁) (B₂ := B₂)) Measure.Set.univ := Safe.inr (Safe.var _)
  refine (Safe.Meaning.subst_at a aSafe _ (closingResidual_safe _ .refl packSafe) substituted input _
    (closingResidual_at _ .refl packSafe input)).trans ?_
  rw [inSecond_at]
  exact joins.second_at (L := []) aSafe firstSafe secondSafe () _ _

theorem Cells.Joins.defined {cells : Cells (.sum B₁ B₂ :: Δ) L} {cells₁ : Cells (B₁ :: Δ) L}
    {cells₂ : Cells (B₂ :: Δ) L} (joins : Cells.Joins cells cells₁ cells₂) :
    cells₁.Defined → cells₂.Defined → cells.Defined := by
  induction joins with
  | nil => exact fun _ _ => trivial
  | cons place _ inner =>
      exact fun safe₁ safe₂ => ⟨place.safe safe₁.1 safe₂.1, safe₁.2.1, inner safe₁.2.2 safe₂.2.2⟩

theorem Cells.Joins.first {cells : Cells (.sum B₁ B₂ :: Δ) L} {cells₁ : Cells (B₁ :: Δ) L}
    {cells₂ : Cells (B₂ :: Δ) L} (joins : Cells.Joins cells cells₁ cells₂) :
    cells₂.Defined → Cells.Through (closingResidual (inFirst (B₂ := B₂)) .refl) cells cells₁ := by
  induction joins with
  | nil => exact fun _ => .nil
  | cons place _ inner => exact fun safe₂ => .cons (place.firstPlace safe₂.1) (inner safe₂.2.2)

theorem Cells.Joins.second {cells : Cells (.sum B₁ B₂ :: Δ) L} {cells₁ : Cells (B₁ :: Δ) L}
    {cells₂ : Cells (B₂ :: Δ) L} (joins : Cells.Joins cells cells₁ cells₂) :
    cells₁.Defined → Cells.Through (closingResidual (inSecond (B₁ := B₁)) .refl) cells cells₂ := by
  induction joins with
  | nil => exact fun _ => .nil
  | cons place _ inner => exact fun safe₁ => .cons (place.secondPlace safe₁.1) (inner safe₁.2.2)

theorem reads_defined : {Γ : Ctx} → (reads : Reads Δ L Γ) →
    (∀ {ty : Ty} (boundVar : Var Γ ty), Safe (reads.subst boundVar) Measure.Set.univ) → reads.Defined
  | _, .nil, _ => trivial
  | _, .cons _ rest, safe => ⟨safe .head, reads_defined rest fun boundVar => safe (.tail boundVar)⟩
  | _, .same _, _ => trivial

theorem J.join {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ} {b : Frame Δ Γ}
    {v : Val Γ (.sum C C')} {w : Val Δ (.sum C C')}
    {M₁ : Code (C :: Γ) g A} {M₂ : Code (C' :: Γ) g A}
    {R₁ : Code (C :: Δ) h₁ B₁} {R₂ : Code (C' :: Δ) h₂ B₂}
    {cells : Cells (.sum B₁ B₂ :: Δ₀) L} {cells₁ : Cells (B₁ :: Δ₀) L} {cells₂ : Cells (B₂ :: Δ₀) L}
    {reads : Reads (.sum B₁ B₂ :: Δ₀) L (A :: Γ₀)} {reads₁ : Reads (B₁ :: Δ₀) L (A :: Γ₀)}
    {reads₂ : Reads (B₂ :: Δ₀) L (A :: Γ₀)}
    (translates : b.translate v = some w)
    (first : J (.cons sourceBase) (.cons residualBase) (b.pass C) M₁ R₁ ⟨L, cells₁, reads₁⟩)
    (second : J (.cons sourceBase) (.cons residualBase) (b.pass C') M₂ R₂ ⟨L, cells₂, reads₂⟩)
    (joinsCells : Cells.Joins cells cells₁ cells₂)
    (joinsReads : ∀ {ty : Ty} (boundVar : Var (A :: Γ₀) ty),
      Joins L (reads.subst boundVar) (reads₁.subst boundVar) (reads₂.subst boundVar))
    (vSafe : Safe v Measure.Set.univ) (wSafe : Safe w Measure.Set.univ) :
    J sourceBase residualBase b (Code.sumCases v M₁ M₂)
      (Code.sumCases w
        (raiseRight (Grade.join h₂ .prob) (Code.bind R₁ (Code.ret (inFirst (B₂ := B₂)))))
        (raiseLeft (Grade.join h₁ .prob) (Code.bind R₂ (Code.ret (inSecond (B₁ := B₁))))))
      ⟨L, cells, reads⟩ := by
  refine ⟨fun safe => ?_⟩
  obtain ⟨safe₁, _⟩ := first.holds (b.pass_defined C safe)
  obtain ⟨safe₂, _⟩ := second.holds (b.pass_defined C' safe)
  have joined : Frame.Defined ⟨L, cells, reads⟩ :=
    ⟨joinsCells.defined safe₁.cells safe₂.cells, reads_defined reads fun boundVar =>
      (joinsReads boundVar).safe (reads₁.allSafe safe₁.reads boundVar) (reads₂.allSafe safe₂.reads boundVar)⟩
  have left : Frame.Closes .refl .refl ⟨L, cells₁, reads₁⟩ (Code.ret (inFirst (B₂ := B₂)))
      ⟨L, cells, reads⟩ :=
    .pack (Thin.id _) (Cells.selected_id _) (fun _ => joinsCells.first safe₂.cells)
      (fun _ {_} boundVar => by
        rw [Reads.vals_get, Reads.restrict_get]
        cases boundVar <;> exact (joinsReads _).first (reads₂.allSafe safe₂.reads _))
      (fun _ => Safe.inl (Safe.var _)) (fun _ => joined)
  have right : Frame.Closes .refl .refl ⟨L, cells₂, reads₂⟩ (Code.ret (inSecond (B₁ := B₁)))
      ⟨L, cells, reads⟩ :=
    .pack (Thin.id _) (Cells.selected_id _) (fun _ => joinsCells.second safe₁.cells)
      (fun _ {_} boundVar => by
        rw [Reads.vals_get, Reads.restrict_get]
        cases boundVar <;> exact (joinsReads _).second (reads₁.allSafe safe₁.reads _))
      (fun _ => Safe.inr (Safe.var _)) (fun _ => joined)
  have whole : J sourceBase residualBase b (Code.sumCases v M₁ M₂)
      (Code.sumCases w
        (raiseRight (Grade.join h₂ .prob) (Code.bind R₁ (Code.ret (inFirst (B₂ := B₂)))))
        (raiseLeft (Grade.join h₁ .prob) (Code.bind R₂ (Code.ret (inSecond (B₁ := B₁))))))
      ⟨L, cells, reads⟩ :=
    Case.J.case translates (J.close first left) (J.close second right) vSafe wSafe
  exact whole.holds safe

def tagReads (reads₁ : Reads (B₁ :: Δ) L Γ) (reads₂ : Reads (B₂ :: Δ) L Γ) : Reads (.sum B₁ B₂ :: Δ) L Γ :=
  Reads.ofAssignment _ (.base fun boundVar => tag L (reads₁.subst boundVar) (reads₂.subst boundVar))

theorem tagReads_joins (reads₁ : Reads (B₁ :: Δ) L Γ) (reads₂ : Reads (B₂ :: Δ) L Γ) :
    ∀ {ty : Ty} (boundVar : Var Γ ty),
      Joins L ((tagReads reads₁ reads₂).subst boundVar) (reads₁.subst boundVar) (reads₂.subst boundVar) :=
  fun boundVar => by
    unfold tagReads
    rw [Reads.ofAssignment_subst]
    exact .tagged _ _

theorem J.joinTagged {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ} {b : Frame Δ Γ}
    {v : Val Γ (.sum C C')} {w : Val Δ (.sum C C')}
    {M₁ : Code (C :: Γ) g A} {M₂ : Code (C' :: Γ) g A}
    {R₁ : Code (C :: Δ) h₁ B₁} {R₂ : Code (C' :: Δ) h₂ B₂}
    {cells : Cells (.sum B₁ B₂ :: Δ₀) L} {cells₁ : Cells (B₁ :: Δ₀) L} {cells₂ : Cells (B₂ :: Δ₀) L}
    {reads₁ : Reads (B₁ :: Δ₀) L (A :: Γ₀)} {reads₂ : Reads (B₂ :: Δ₀) L (A :: Γ₀)}
    (translates : b.translate v = some w)
    (first : J (.cons sourceBase) (.cons residualBase) (b.pass C) M₁ R₁ ⟨L, cells₁, reads₁⟩)
    (second : J (.cons sourceBase) (.cons residualBase) (b.pass C') M₂ R₂ ⟨L, cells₂, reads₂⟩)
    (joinsCells : Cells.Joins cells cells₁ cells₂)
    (vSafe : Safe v Measure.Set.univ) (wSafe : Safe w Measure.Set.univ) :
    J sourceBase residualBase b (Code.sumCases v M₁ M₂)
      (Code.sumCases w
        (raiseRight (Grade.join h₂ .prob) (Code.bind R₁ (Code.ret (inFirst (B₂ := B₂)))))
        (raiseLeft (Grade.join h₁ .prob) (Code.bind R₂ (Code.ret (inSecond (B₁ := B₁))))))
      ⟨L, cells, tagReads reads₁ reads₂⟩ :=
  J.join translates first second joinsCells (tagReads_joins reads₁ reads₂) vSafe wSafe

theorem joins_nil (L : Ctx) (B₁ B₂ : Ty) (Δ : Ctx) : ∀ {ty : Ty} (boundVar : Var [] ty),
    Joins L ((Reads.nil : Reads (.sum B₁ B₂ :: Δ) L []).subst boundVar)
      ((Reads.nil : Reads (B₁ :: Δ) L []).subst boundVar)
      ((Reads.nil : Reads (B₂ :: Δ) L []).subst boundVar) :=
  fun boundVar => nomatch boundVar

theorem joins_cons {value : Val (L ++ .sum B₁ B₂ :: Δ) A} {first : Val (L ++ B₁ :: Δ) A}
    {second : Val (L ++ B₂ :: Δ) A} {reads : Reads (.sum B₁ B₂ :: Δ) L Γ}
    {reads₁ : Reads (B₁ :: Δ) L Γ} {reads₂ : Reads (B₂ :: Δ) L Γ}
    (head : Joins L value first second)
    (rest : ∀ {ty : Ty} (boundVar : Var Γ ty),
      Joins L (reads.subst boundVar) (reads₁.subst boundVar) (reads₂.subst boundVar)) :
    ∀ {ty : Ty} (boundVar : Var (A :: Γ) ty),
      Joins L ((Reads.cons value reads).subst boundVar) ((Reads.cons first reads₁).subst boundVar)
        ((Reads.cons second reads₂).subst boundVar)
  | _, .head => head
  | _, .tail boundVar => rest boundVar

theorem joined_nil {first : ∀ {ty : Ty}, Var [] ty → Val (L ++ B₁ :: Δ) ty}
    {second : ∀ {ty : Ty}, Var [] ty → Val (L ++ B₂ :: Δ) ty} : ∀ {ty : Ty} (boundVar : Var [] ty),
    Joins L ((Reads.nil : Reads (.sum B₁ B₂ :: Δ) L []).subst boundVar) (first boundVar) (second boundVar) :=
  fun boundVar => nomatch boundVar

theorem joined_cons {value : Val (L ++ .sum B₁ B₂ :: Δ) A} {reads : Reads (.sum B₁ B₂ :: Δ) L Γ}
    {first : ∀ {ty : Ty}, Var (A :: Γ) ty → Val (L ++ B₁ :: Δ) ty}
    {second : ∀ {ty : Ty}, Var (A :: Γ) ty → Val (L ++ B₂ :: Δ) ty}
    (head : Joins L value (first .head) (second .head))
    (rest : ∀ {ty : Ty} (boundVar : Var Γ ty),
      Joins L (reads.subst boundVar) (first (.tail boundVar)) (second (.tail boundVar))) :
    ∀ {ty : Ty} (boundVar : Var (A :: Γ) ty),
      Joins L ((Reads.cons value reads).subst boundVar) (first boundVar) (second boundVar)
  | _, .head => head
  | _, .tail boundVar => rest boundVar

end RePPL.Inference.Marginal.Frame.Join
