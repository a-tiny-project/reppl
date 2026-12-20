module

public import RePPL.Ch.Data.Field
public import RePPL.Ch.Meaning.Safe.Values
meta import RePPL.Ch.Surface.Notation
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Field

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Space.Types
open RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Safe.Values
open Probability Probability.QuasiBorel

variable {context : Ctx} {source target item query value : Ty}

@[trust_claim] theorem pullback_safe :
    Safe (pullback (context := context) (source := source) (target := target)
      (value := value)) Measure.Set.univ :=
  Safe.lam (Safe.app (Safe.var _) (Safe.app (Safe.var _) (Safe.var _)))

@[trust_claim] theorem pullback_apply
    (coordinates : Hom (space source) (space target)) (field : Hom (space target) (space value))
    (env : (environment context).Carrier) (point : (space source).Carrier) :
    meaning (pullback (context := context) (source := source) (target := target) (value := value))
      pullback_safe (field, coordinates, env) point = field (coordinates point) := by
  erw [lam_apply _ _ (Safe.app (Safe.var _) (Safe.app (Safe.var _) (Safe.var _))),
    app_apply _ _ _ (Safe.var _) (Safe.app (Safe.var _) (Safe.var _)),
    app_apply _ _ _ (Safe.var _) (Safe.var _), var_apply, var_apply, var_apply]
  rfl

private theorem step_safe :
    Safe (ch% items, contribute, combine, initial, point, part, rest ⊢
      combine (contribute part point) rest :
        Val (value :: item :: query :: value :: .arrow value (.arrow value value) ::
          .arrow item (.arrow query value) :: .list item :: context) value) Measure.Set.univ :=
  Safe.app (Safe.app (Safe.var _) (Safe.app (Safe.app (Safe.var _) (Safe.var _)) (Safe.var _)))
    (Safe.var _)

@[trust_claim] theorem foldMap_safe :
    Safe (foldMap (context := context) (item := item) (query := query) (value := value))
      Measure.Set.univ :=
  Safe.lam (Safe.listFold (Safe.lam (Safe.lam step_safe)) (Safe.var _) (Safe.var _))

@[trust_claim] theorem foldMap_apply
    (items : List (space item).Carrier)
    (contribute : Hom (space item) (space (.arrow query value)))
    (combine : Hom (space value) (space (.arrow value value)))
    (initial : (space value).Carrier) (env : (environment context).Carrier)
    (point : (space query).Carrier) :
    meaning (foldMap (context := context) (item := item) (query := query) (value := value))
      foldMap_safe (initial, combine, contribute, FirstOrder.List.encode items, env) point =
        items.foldr (fun x rest => combine (contribute x point) rest) initial := by
  have cell := step_safe (context := context) (item := item) (query := query) (value := value)
  erw [lam_apply _ _ (Safe.listFold (Safe.lam (Safe.lam cell)) (Safe.var _) (Safe.var _)),
    listFold_apply _ _ _ _ (Safe.lam (Safe.lam cell)) (Safe.var _) (Safe.var _),
    var_apply, var_apply]
  dsimp only [lookup, Space.first, Space.second, Hom.comp]
  rw [FirstOrder.List.decode_encode]
  congr 1
  funext x rest
  erw [lam_apply _ _ (Safe.lam cell), lam_apply _ _ cell,
    app_apply _ _ _ (Safe.app (Safe.var _)
      (Safe.app (Safe.app (Safe.var _) (Safe.var _)) (Safe.var _))) (Safe.var _),
    app_apply _ _ _ (Safe.var _) (Safe.app (Safe.app (Safe.var _) (Safe.var _)) (Safe.var _)),
    app_apply _ _ _ (Safe.app (Safe.var _) (Safe.var _)) (Safe.var _),
    app_apply _ _ _ (Safe.var _) (Safe.var _)]
  simp only [var_apply]
  rfl

end RePPL.Ch.Field
