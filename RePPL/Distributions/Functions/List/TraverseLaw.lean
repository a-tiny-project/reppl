module

public import RePPL.Distributions.Functions.List.Traverse
public import RePPL.Ch.Meaning.Fold.CollectM
public import RePPL.Ch.Meaning.Fold.Split
public import Probability.Measure.Configuration.Integral
public import Probability.Measure.Kernel.Measurable
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Functions.List

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Space.Types
open RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Safe.Values RePPL.Ch.Meaning.Safe.Rules
open RePPL.Ch.Meaning.FirstOrder.List (encode decode decode_encode)
open RePPL.Ch.Meaning.FirstOrder.Fold (kernel kernel_nil_apply kernel_cons_apply)
open RePPL.Ch.Meaning.Fold.Rule.Fold (seq_safe seq_embed unit_embed stepKernel)
open RePPL.Ch.Meaning.Fold.Split (plate plate_safe plate_embed)
open RePPL.Ch.Meaning.Space.Monad.Laws (embed)
open Probability Probability.QuasiBorel Probability.Real
open Probability.Measure (traverseIntegral)

variable {context : Ctx} {item result : Ty}

private abbrev cell :
    Val (.list result :: .arrow (.list result) (.list result) :: result :: context)
      (.list result) := ch% item, rest, items ⊢ rest (item :: items)

private theorem cell_safe :
    Safe (cell (context := context) (result := result)) Measure.Set.univ :=
  Safe.app (Safe.var _) (Safe.listCons (Safe.var _) (Safe.var _))

export RePPL.Ch.Meaning.Fold.CollectM (reverseFn_safe)

@[trust_claim] theorem reverseFn_apply (env : (environment context).Carrier)
    (items : List (space result).Carrier) :
    meaning (reverseFn (c := context) (α := result)) reverseFn_safe env (encode items) =
      encode items.reverse := by
  have safe := cell_safe (context := .list result :: context) (result := result)
  have step := Safe.lam (Safe.lam (Safe.lam safe))
  erw [lam_apply _ _ (Safe.app (Safe.listFold step (Safe.lam (Safe.var _)) (Safe.var _))
      Safe.listNil),
    app_apply _ _ _ (Safe.listFold step (Safe.lam (Safe.var _)) (Safe.var _)) Safe.listNil,
    listFold_apply _ _ _ _ step (Safe.lam (Safe.var _)) (Safe.var _), listNil_apply, var_apply]
  dsimp only [lookup, Space.first, Space.second, Hom.comp]
  rw [decode_encode]
  generalize encode items = input
  suffices ∀ after : List (space result).Carrier,
      items.foldr (fun head rest => meaning _ step (input, env) head rest)
        (meaning (.lam (.var .head) :
            Val (.list result :: context) (.arrow (.list result) (.list result)))
          (Safe.lam (Safe.var _)) (input, env))
        (encode after) = encode (items.reverse ++ after) by
    simpa only [List.append_nil] using this []
  induction items with
  | nil =>
    intro after
    erw [List.foldr_nil, lam_apply _ _ (Safe.var _), var_apply]
    rfl
  | cons head items ih =>
    intro after
    erw [List.foldr_cons, lam_apply _ _ (Safe.lam (Safe.lam safe)),
      lam_apply _ _ (Safe.lam safe), lam_apply _ _ safe,
      app_apply _ _ _ (Safe.var _) (Safe.listCons (Safe.var _) (Safe.var _)),
      listCons_apply _ _ _ (Safe.var _) (Safe.var _)]
    simp only [var_apply]
    dsimp only [lookup, Space.first, Space.second, Hom.comp]
    rw [decode_encode, ih, List.reverse_cons, List.append_assoc]
    rfl

private abbrev Args (item result : Ty) (context : Ctx) :=
  .arrow item (.thunk .prob result) :: .list item :: context

private abbrev push :
    Code (item :: .list result :: Args item result context) .prob (.list result) :=
  ch% draw, results, part ⊢ do
    let result ← force (draw part)
    return result :: results

private theorem push_safe :
    Safe (push (context := context) (item := item) (result := result)) Measure.Set.univ :=
  seq_safe (grade := .prob) (Safe.force (Safe.app (Safe.var _) (Safe.var _)))
    (Safe.ret (Safe.listCons (Safe.var _) (Safe.var _)))

@[trust_claim] theorem traverse_safe :
    Safe (traverse (context := context) (item := item) (result := result)) Measure.Set.univ :=
  seq_safe (grade := .prob) (plate_safe push_safe (Safe.var (.tail .head)))
    (Safe.ret (Safe.app reverseFn_safe (Safe.var .head)))

private theorem collect {α : Type} (draw : α → SFinite.Law (space result))
    (k : α → Hom (space (.list result)) (SFinite.object (space (.list result))))
    (finish : Hom (space (.list result)) (SFinite.object (space (.list result))))
    (done : ∀ acc, finish (encode acc) = SFinite.pure (space (.list result)) (encode acc.reverse))
    (step : ∀ x acc, ∃ prepend : Hom (space result) (SFinite.object (space (.list result))),
      k x (encode acc) = SFinite.bind (draw x) prepend ∧
      ∀ y, prepend y = SFinite.pure (space (.list result)) (encode (y :: acc)))
    (items : List α) (acc : List (space result).Carrier)
    {f : (space (.list result)).Carrier → ENNReal}
    (mf : Measure.ENNRealMeasurable (space (.list result)).toMeasurable f) :
    Measure.lintegral (SFinite.bind (kernel k items (encode acc)) finish).val f =
      traverseIntegral (fun x => (draw x).val) items (fun ys => f (encode (acc.reverse ++ ys))) := by
  induction items generalizing acc with
  | nil =>
    rw [kernel_nil_apply, SFinite.pure_bind, done, SFinite.pure_val,
      Measure.lintegral_dirac _ _ mf, traverseIntegral, List.append_nil]
  | cons x xs ih =>
    obtain ⟨prepend, update, prepended⟩ := step x acc
    rw [kernel_cons_apply, SFinite.bind_assoc, update, SFinite.bind_assoc, SFinite.bind_val,
      Measure.Measure.lintegral_bind _ _ mf, traverseIntegral]
    apply Measure.lintegral_congr
    intro y
    rw [SFinite.toKernel_apply]
    change Measure.lintegral (SFinite.bind (prepend y)
      (Hom.comp (SFinite.extend finish) (kernel k xs))).val f = _
    rw [prepended, SFinite.pure_bind]
    change Measure.lintegral (SFinite.bind (kernel k xs (encode (y :: acc))) finish).val f = _
    rw [ih]
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

@[trust_claim] theorem lintegral_traverse
    (items : List (space item).Carrier)
    (draw : Hom (space item) (space (.thunk .prob result)))
    (env : (environment context).Carrier)
    {f : (space (.list result)).Carrier → ENNReal}
    (mf : Measure.ENNRealMeasurable (space (.list result)).toMeasurable f) :
    Measure.lintegral (embed .prob (space (.list result))
        (meaning (traverse (context := context) (item := item) (result := result))
          traverse_safe (draw, encode items, env))).val f =
      traverseIntegral (fun x => (embed .prob (space result) (draw x)).val) items
        (fun ys => f (encode ys)) := by
  have step := push_safe (context := context) (item := item) (result := result)
  have rows : Safe (Val.var (.tail .head) : Val (Args item result context) (.list item))
      Measure.Set.univ := Safe.var _
  erw [seq_embed (grade := .prob) _ _ _ (plate_safe step rows)
    (Safe.ret (Safe.app reverseFn_safe (Safe.var .head))), plate_embed step rows,
    var_apply]
  dsimp only [lookup, Space.first, Space.second, Hom.comp]
  rw [decode_encode]
  refine collect (fun x => embed .prob (space result) (draw x)) _ _ ?_ ?_ items [] mf
  · intro acc
    erw [unit_embed (grade := .prob) _ _ (Safe.app reverseFn_safe (Safe.var .head)),
      app_apply _ _ _ reverseFn_safe (Safe.var .head), var_apply]
    exact congrArg (SFinite.pure _) (reverseFn_apply _ acc)
  · intro x acc
    unfold stepKernel
    dsimp only [Hom.comp, Space.pair, Hom.constant, Hom.identity]
    erw [seq_embed (grade := .prob) _ _ _ (Safe.force (Safe.app (Safe.var _) (Safe.var _)))
      (Safe.ret (Safe.listCons (Safe.var _) (Safe.var _))),
      force_apply _ _ (Safe.app (Safe.var _) (Safe.var _)),
      app_apply _ _ _ (Safe.var _) (Safe.var _), var_apply, var_apply]
    refine ⟨_, rfl, ?_⟩
    intro y
    dsimp only [Hom.comp, Space.pair, Hom.constant, Hom.identity]
    erw [unit_embed (grade := .prob) _ _ (Safe.listCons (Safe.var _) (Safe.var _)),
      listCons_apply _ _ _ (Safe.var _) (Safe.var _), var_apply, var_apply]
    dsimp only [lookup, Space.first, Space.second, Hom.comp]
    rw [decode_encode]

end RePPL.Distributions.Functions.List
