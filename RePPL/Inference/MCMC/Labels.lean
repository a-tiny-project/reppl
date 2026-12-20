module

public import RePPL.Inference.MCMC.Plate
public import RePPL.Distributions.Functions.List.Along

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Labels

section Keep

open Probability Probability.QuasiBorel
open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types Ch.Meaning.Safe.Meaning
open RePPL.Ch.Surface.Derived.Fold (unit)
open RePPL.Ch.Meaning.FirstOrder.Fold (append)
open RePPL.Ch.Meaning.FirstOrder.List (decode encode decode_encode encode_decode)
open RePPL.Ch.Meaning.Fold.Hoist (Drawn)
open RePPL.Ch.Meaning.Fold.Conditional (Others)
open RePPL.Ch.Meaning.Fold.Laws.Fold (append_safe append_apply)
open RePPL.Distributions.Functions.List.Along (takeAlong dropAlong zipAlong takeAlong_safe dropAlong_safe
  zipAlong_safe takeAlong_apply dropAlong_apply zipAlong_apply)

theorem zip_parts {A B : Type} : ∀ entries : List (A × B),
    (entries.map Prod.fst).zip (entries.map Prod.snd) = entries
  | [] => rfl
  | entry :: entries => congrArg (List.cons entry) (zip_parts entries)

theorem zip_front {A B : Type} : ∀ (first : List (A × B)) (rest : List B),
    (first.map Prod.fst).zip ((first.map Prod.snd ++ rest).take (first.map Prod.fst).length) =
      first
  | [], _ => rfl
  | entry :: first, rest => congrArg (List.cons entry) (zip_front first rest)

theorem zip_back {A B : Type} : ∀ (before last : List (A × B)),
    (last.map Prod.fst).zip (((before ++ last).map Prod.snd).drop before.length) = last
  | [], last => zip_parts last
  | _ :: before, last => zip_back before last

/-- The first record from the labels of all three: its rows zipped with the
labels at their positions. -/
theorem keep_front {A B : Type} (first between last : List (A × B)) :
    (first.map Prod.fst).zip
        (((first ++ between ++ last).map Prod.snd).take (first.map Prod.fst).length) = first := by
  rw [List.append_assoc, List.map_append]
  exact zip_front first _

/-- The second record from the labels of all three: its rows zipped with the
labels past the first two records. -/
theorem keep_later {A B : Type} (first between last : List (A × B)) :
    (last.map Prod.fst).zip
        (((first ++ between ++ last).map Prod.snd).drop
          (first.map Prod.fst ++ between.map Prod.fst).length) = last := by
  rw [← List.map_append, List.length_map]
  exact zip_back (first ++ between) last

variable {context : Ctx} {left right : Grade} {element item tables : Ty}
  {front middle later : Val context (.list element)}

/-- **The other sites' records, read back from a value that computes the
labels.** The front sites' rows paired with the labels at their positions, and
the later sites' rows paired with the labels past the front and middle sites. -/
def keepFrom {current : Ty} (labels : Val (current :: context) (.list item))
    (front middle later : Val context (.list element)) :
    Val (current :: context) (Others element item) :=
  Phrase.pair
    (zipAlong (front.weaken current) (takeAlong (front.weaken current) labels))
    (zipAlong (later.weaken current)
      (dropAlong (append (front.weaken current) (middle.weaken current)) labels))

variable {current : Ty} {labels : Val (current :: context) (.list item)}

theorem keepFrom_safe (labelsSafe : Safe labels Measure.Set.univ)
    (frontSafe : Safe front Measure.Set.univ) (middleSafe : Safe middle Measure.Set.univ)
    (laterSafe : Safe later Measure.Set.univ) :
    Safe (keepFrom labels front middle later) Measure.Set.univ := by
  have frontWeak : Safe (front.weaken current) Measure.Set.univ := Safe.rename _ _ frontSafe
  have middleWeak : Safe (middle.weaken current) Measure.Set.univ := Safe.rename _ _ middleSafe
  have laterWeak : Safe (later.weaken current) Measure.Set.univ := Safe.rename _ _ laterSafe
  exact Safe.pair (zipAlong_safe frontWeak (takeAlong_safe frontWeak labelsSafe))
    (zipAlong_safe laterWeak (dropAlong_safe (append_safe frontWeak middleWeak) labelsSafe))

theorem keepFrom_apply (labelsSafe : Safe labels Measure.Set.univ)
    (frontSafe : Safe front Measure.Set.univ) (middleSafe : Safe middle Measure.Set.univ)
    (laterSafe : Safe later Measure.Set.univ)
    (safe : Safe (keepFrom labels front middle later) Measure.Set.univ)
    (point : (space current).Carrier) (input : (environment context).Carrier) :
    meaning (keepFrom labels front middle later) safe (point, input) =
      (encode (element := Drawn element item) ((decode (meaning front frontSafe input)).zip
          ((decode (meaning labels labelsSafe (point, input))).take
            (decode (meaning front frontSafe input)).length)),
        encode (element := Drawn element item) ((decode (meaning later laterSafe input)).zip
          ((decode (meaning labels labelsSafe (point, input))).drop
            (decode (meaning front frontSafe input) ++
              decode (meaning middle middleSafe input)).length))) := by
  have frontWeak : Safe (front.weaken current) Measure.Set.univ := Safe.rename _ _ frontSafe
  have middleWeak : Safe (middle.weaken current) Measure.Set.univ := Safe.rename _ _ middleSafe
  have laterWeak : Safe (later.weaken current) Measure.Set.univ := Safe.rename _ _ laterSafe
  have takenSafe := takeAlong_safe frontWeak labelsSafe
  have appendedSafe := append_safe frontWeak middleWeak
  have droppedSafe := dropAlong_safe appendedSafe labelsSafe
  have beforeSafe := zipAlong_safe frontWeak takenSafe
  have afterSafe := zipAlong_safe laterWeak droppedSafe
  have frontSame : meaning (front.weaken current) frontWeak (point, input) =
      meaning front frontSafe input :=
    rename_at front frontSafe (Renaming.weaken current) frontWeak (point, input) input
      fun _ => rfl
  have middleSame : meaning (middle.weaken current) middleWeak (point, input) =
      meaning middle middleSafe input :=
    rename_at middle middleSafe (Renaming.weaken current) middleWeak (point, input) input
      fun _ => rfl
  have laterSame : meaning (later.weaken current) laterWeak (point, input) =
      meaning later laterSafe input :=
    rename_at later laterSafe (Renaming.weaken current) laterWeak (point, input) input
      fun _ => rfl
  have first : decode (meaning _ beforeSafe (point, input)) =
      (decode (meaning front frontSafe input)).zip
        ((decode (meaning labels labelsSafe (point, input))).take
          (decode (meaning front frontSafe input)).length) := by
    rw [zipAlong_apply beforeSafe frontWeak takenSafe, takeAlong_apply takenSafe frontWeak labelsSafe,
      frontSame]
  have second : decode (meaning _ afterSafe (point, input)) =
      (decode (meaning later laterSafe input)).zip
        ((decode (meaning labels labelsSafe (point, input))).drop
          (decode (meaning front frontSafe input) ++
            decode (meaning middle middleSafe input)).length) := by
    rw [zipAlong_apply afterSafe laterWeak droppedSafe,
      dropAlong_apply droppedSafe appendedSafe labelsSafe,
      append_apply appendedSafe frontWeak middleWeak, decode_encode, frontSame, middleSame,
      laterSame]
    rfl
  refine (Safe.Rules.pair_apply _ _ safe beforeSafe afterSafe (point, input)).trans ?_
  exact congr (congrArg Prod.mk ((encode_decode _).symm.trans (congrArg (encode (element := Drawn element item)) first)))
    ((encode_decode _).symm.trans (congrArg (encode (element := Drawn element item)) second))

/-- **The other sites' records, read back from the labels.** `keepFrom` at the
labels themselves, for a model whose result is its labels. -/
def keep (front middle later : Val context (.list element)) :
    Val (.list item :: context) (Others element item) :=
  keepFrom (Phrase.var .head) front middle later

end Keep

end RePPL.Inference.MCMC.Labels
