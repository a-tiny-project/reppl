module

public import RePPL.Ch.Meaning.Safe.Meaning
public import RePPL.Ch.Meaning.Space.Append

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.PartialRenaming

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Syntax.Binding
open Syntax.Binding.Append (inFront inBack dropFront dropFront_inFront dropFront_inBack inBack_of_dropFront)
open Space.Append (join lookup_join_inFront lookup_join_inBack)

private def choose {source target : Ctx} (reading : PartialRenaming source target) :
    Renaming source (source ++ target) :=
  fun boundVar => match reading boundVar with
    | some image => inBack source image
    | none => inFront boundVar

private theorem drop_choose {source target : Ctx} (reading : PartialRenaming source target)
    {ty : Ty} (boundVar : Var source ty) : dropFront source (choose reading boundVar) = reading boundVar := by
  cases found : reading boundVar with
  | none => simp only [choose, found, dropFront_inFront]
  | some image => simp only [choose, found, dropFront_inBack]

theorem meaning_at {source target : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) (kept : Phrase target judgment)
    (reading : PartialRenaming source target)
    (found : Syntax.Binding.PartialRenaming.renameOption phrase reading = some kept)
    (safe : Safe phrase Measure.Set.univ) (keptSafe : Safe kept Measure.Set.univ)
    (input : (Space.Types.environment source).Carrier)
    (other : (Space.Types.environment target).Carrier)
    (agree : ∀ {ty : Ty} (boundVar : Var source ty) (image : Var target ty),
      reading boundVar = some image → Space.Types.lookup boundVar input = Space.Types.lookup image other) :
    Meaning.meaning phrase safe input = Meaning.meaning kept keptSafe other := by
  let sourceMap : Renaming source (source ++ target) := choose reading
  let targetMap : Renaming target (source ++ target) := inBack source
  let combined := join source input other
  have renamedFound : Syntax.Binding.PartialRenaming.renameOption (phrase.rename sourceMap) (dropFront source) =
      some kept :=
    (Syntax.Binding.PartialRenaming.renameOption_rename phrase sourceMap (dropFront source) reading
      (fun boundVar => drop_choose reading boundVar)).trans found
  have restored : kept.rename targetMap = phrase.rename sourceMap :=
    Syntax.Binding.PartialRenaming.rename_of_renameOption (phrase.rename sourceMap) (dropFront source)
      targetMap (fun boundVar image found => inBack_of_dropFront source boundVar image found) renamedFound
  have sourceSafe := Safe.rename phrase sourceMap safe
  have targetSafe := Safe.rename kept targetMap keptSafe
  have sourceAt := Meaning.rename_at phrase safe sourceMap sourceSafe combined input (fun boundVar => by
    cases at_ : reading boundVar with
    | none => simp only [sourceMap, choose, at_, combined, lookup_join_inFront]
    | some image =>
        simp only [sourceMap, choose, at_, combined, lookup_join_inBack]
        exact (agree boundVar image at_).symm)
  have targetAt := Meaning.rename_at kept keptSafe targetMap targetSafe combined other
    (fun boundVar => lookup_join_inBack source input other boundVar)
  have same : Meaning.meaning (phrase.rename sourceMap) sourceSafe =
      Meaning.meaning (kept.rename targetMap) targetSafe := by
    exact Meaning.meaning_congr sourceSafe targetSafe restored.symm
  exact sourceAt.symm.trans ((congrArg (fun meaning => meaning combined) same).trans targetAt)

private def fillAll : (source : Ctx) → {target : Ctx} → Substitution source target →
    Substitution (source ++ target) target
  | [], _, _, _, boundVar => .var boundVar
  | _ :: _, _, fill, _, .head => fill .head
  | _ :: rest, _, fill, _, .tail boundVar => fillAll rest (fun inner => fill (.tail inner)) boundVar

private theorem fillAll_inBack : (source : Ctx) → {target : Ctx} →
    (fill : Substitution source target) → {ty : Ty} → (boundVar : Var target ty) →
      fillAll source fill (inBack source boundVar) = .var boundVar
  | [], _, _, _, _ => rfl
  | _ :: rest, _, fill, _, boundVar => fillAll_inBack rest (fun inner => fill (.tail inner)) boundVar

private theorem fillAll_safe : (source : Ctx) → {target : Ctx} →
    (fill : Substitution source target) →
    (∀ {ty : Ty} (boundVar : Var source ty), Safe (fill boundVar) Measure.Set.univ) →
      ∀ {ty : Ty} (boundVar : Var (source ++ target) ty),
        Safe (fillAll source fill boundVar) Measure.Set.univ
  | [], _, _, _, _, boundVar => Safe.var boundVar
  | _ :: _, _, _, fillSafe, _, .head => fillSafe .head
  | _ :: rest, _, fill, fillSafe, _, .tail boundVar =>
      fillAll_safe rest (fun inner => fill (.tail inner)) (fun inner => fillSafe (.tail inner)) boundVar

/-- STRENGTHENING keeps safety. A phrase safe everywhere, read through a
partial renaming that keeps every variable it mentions, is safe everywhere in
the smaller context, given a safe value to stand for each variable of the
larger one. -/
theorem safe_of_renameOption {source target : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) (kept : Phrase target judgment)
    (reading : PartialRenaming source target)
    (found : Syntax.Binding.PartialRenaming.renameOption phrase reading = some kept)
    (fill : Substitution source target)
    (fillSafe : ∀ {ty : Ty} (boundVar : Var source ty), Safe (fill boundVar) Measure.Set.univ)
    (safe : Safe phrase Measure.Set.univ) : Safe kept Measure.Set.univ := by
  have renamedFound : Syntax.Binding.PartialRenaming.renameOption (phrase.rename (choose reading))
      (dropFront source) = some kept :=
    (Syntax.Binding.PartialRenaming.renameOption_rename phrase (choose reading) (dropFront source) reading
      (fun boundVar => drop_choose reading boundVar)).trans found
  have restored : kept.rename (inBack source) = phrase.rename (choose reading) :=
    Syntax.Binding.PartialRenaming.rename_of_renameOption (phrase.rename (choose reading))
      (dropFront source) (inBack source)
      (fun boundVar image found => inBack_of_dropFront source boundVar image found) renamedFound
  have lifted : Safe (kept.rename (inBack source)) Measure.Set.univ :=
    restored ▸ Safe.rename phrase (choose reading) safe
  exact (Safe.Substitution.rename_safe_reflect kept (inBack source) (fillAll source fill)
    (fun boundVar => fillAll_inBack source fill boundVar)
    (Safe.Substitution.SafeKit.Images.ofSafe (fillAll_safe source fill fillSafe))
    (fun _ => trivial) lifted).1

end RePPL.Ch.Meaning.Safe.PartialRenaming
