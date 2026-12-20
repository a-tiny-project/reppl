module

public import RePPL.Ch.Data.Field
public import RePPL.Ch.Surface.Derived.ListLaw
public import Probability.Measure.Configuration.Fold
import RePPL.Ch.Syntax.EvalSimp
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Field

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open Surface.Derived.ListLaw (denoteEncode denoteDecode_encode)
open Probability.Measure (Unordered unorder)

variable {context : Ctx} {base : Base} {source target item query value : Ty}

@[trust_claim] theorem pullback_eval
    (pure : Pure (pullback (context := context) (source := source) (target := target) (value := value)))
    (coordinates : source.denote base → target.denote base)
    (field : target.denote base → value.denote base)
    (env : Env base context) (point : source.denote base) :
    pullback.eval base pure (field, coordinates, env) point = field (coordinates point) := by
  simp only [pullback, phrase_eval, Ty.share, Var.get]

section FoldMap

variable (pure : Pure (foldMap (context := context) (item := item) (query := query) (value := value)))
    (items : List (item.denote base)) (contribute : item.denote base → query.denote base → value.denote base)
    (combine : value.denote base → value.denote base → value.denote base)
    (initial : value.denote base) (env : Env base context) (point : query.denote base)

@[trust_claim] theorem foldMap_eval :
    foldMap.eval base pure (initial, combine, contribute, denoteEncode base item items, env) point =
      items.foldr (fun x rest => combine (contribute x point) rest) initial := by
  revert pure
  unfold foldMap
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp (Pure.right (Pure.right pure))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, denoteDecode_encode]

@[trust_claim] theorem foldMap_unordered [Std.Associative combine] [Std.Commutative combine] :
    foldMap.eval base pure (initial, combine, contribute, denoteEncode base item items, env) point =
      Unordered.foldMap (unorder items) (fun x => contribute x point) combine initial := by
  rw [foldMap_eval, Unordered.foldMap_unorder]

end FoldMap

@[trust_claim] theorem pullback_foldMap
    (pull : Pure (pullback (context := context) (source := source) (target := target) (value := value)))
    (before : Pure (foldMap (context := context) (item := item) (query := target) (value := value)))
    (after : Pure (foldMap (context := context) (item := item) (query := source) (value := value)))
    (coordinates : source.denote base → target.denote base)
    (items : List (item.denote base)) (contribute : item.denote base → target.denote base → value.denote base)
    (combine : value.denote base → value.denote base → value.denote base)
    (initial : value.denote base) (env : Env base context) (point : source.denote base) :
    pullback.eval base pull
      (foldMap.eval base before (initial, combine, contribute, denoteEncode base item items, env),
        coordinates, env) point =
    foldMap.eval base after
      (initial, combine, fun x => pullback.eval base pull (contribute x, coordinates, env),
        denoteEncode base item items, env) point := by
  simp only [pullback_eval, foldMap_eval]

end RePPL.Ch.Field
