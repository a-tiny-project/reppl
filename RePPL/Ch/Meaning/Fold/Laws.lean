module

public import RePPL.Ch.Meaning.Fold.Rule
public import RePPL.Ch.Meaning.Safe.Equations
import RePPL.Ch.Meaning.Safe.TacticAttr
meta import RePPL.Ch.Meaning.Safe.TacticAttr
meta import Trust.Claim

/-!
# The fold library on global meanings

The laws of `foldM` read off `foldM_embed`: the empty list runs only the
initial code, a head runs one step before the tail, folds whose parts agree
agree, a fold over an appended list folds the first list and then the second,
a fold over a mapped list is the fold whose step reads the mapped element, and
code after a fold that commutes with each step is a fold from the code after
the start. Every part is safe everywhere and is its own argument, so each law
mirrors its `interpret_foldM_*` counterpart with no premise added.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fold.Laws

open Probability Probability.QuasiBorel

namespace Fold

open RePPL.Ch.Surface.Derived.Fold (seq)
open RePPL.Ch.Meaning.FirstOrder.Fold (append map sumOver mapSubst kernel kernel_append kernel_map kernel_congr kernel_fusion)

variable {context : Syntax.Core.Ctx} {grade : Syntax.Type.Grade} {element state : Syntax.Type.Ty}

@[trust_claim, safe_rule] theorem append_safe {xs ys : Syntax.Core.Val context (.list element)}
    (xsSafe : Safe xs Measure.Set.univ) (ysSafe : Safe ys Measure.Set.univ) :
    Safe (append xs ys) Measure.Set.univ :=
  Safe.listFold (Safe.lam (Safe.lam (Safe.listCons (Safe.var _) (Safe.var _)))) ysSafe xsSafe

@[trust_claim] theorem map_safe {source : Syntax.Type.Ty}
    {f : Syntax.Core.Val (source :: context) element} {ys : Syntax.Core.Val context (.list source)}
    (fSafe : Safe f Measure.Set.univ) (ysSafe : Safe ys Measure.Set.univ) :
    Safe (map f ys) Measure.Set.univ :=
  Safe.listFold (Safe.lam (Safe.lam (Safe.listCons (Safe.rename f _ fSafe) (Safe.var _))))
    Safe.listNil ysSafe

@[trust_claim] theorem sumOver_safe {key : Syntax.Type.Ty}
    {keys : Syntax.Core.Val context (.list key)}
    {summand : Syntax.Core.Val (key :: context) (.real .all)}
    (keysSafe : Safe keys Measure.Set.univ) (summandSafe : Safe summand Measure.Set.univ) :
    Safe (sumOver keys summand) Measure.Set.univ :=
  Safe.listFold
    (Safe.lam (Safe.lam (Safe.binary _ (Safe.rename summand _ summandSafe) (Safe.var _))))
    (Safe.literal (.real .all) ⟨0, rfl⟩) keysSafe

@[trust_claim] theorem mapSubst_safe {source : Syntax.Type.Ty}
    {f : Syntax.Core.Val (source :: context) element} (fSafe : Safe f Measure.Set.univ) :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (element :: state :: context) ty),
      Safe (mapSubst (state := state) f boundVar) Measure.Set.univ
  | _, .head => Safe.rename f _ fSafe
  | _, .tail _ => Safe.var _

/-- An appended list means the first list's meaning followed by the second's. -/
@[trust_claim] theorem append_apply {xs ys : Syntax.Core.Val context (.list element)}
    (safe : Safe (append xs ys) Measure.Set.univ) (xsSafe : Safe xs Measure.Set.univ)
    (ysSafe : Safe ys Measure.Set.univ) (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (append xs ys) safe input =
      FirstOrder.List.encode (List.append
        (FirstOrder.List.decode (Safe.Meaning.meaning xs xsSafe input))
        (FirstOrder.List.decode (Safe.Meaning.meaning ys ysSafe input))) := by
  have cellSafe : Safe
      (Syntax.Core.Phrase.listCons
        (Syntax.Core.Phrase.var (Syntax.Core.Var.tail Syntax.Core.Var.head))
        (Syntax.Core.Phrase.var Syntax.Core.Var.head) :
        Syntax.Core.Val (.list element :: element :: context) (.list element))
      Measure.Set.univ := Safe.listCons (Safe.var _) (Safe.var _)
  refine (Safe.Values.listFold_apply _ _ _ safe (Safe.lam (Safe.lam cellSafe)) ysSafe xsSafe
      input).trans
    ?_
  generalize FirstOrder.List.decode (Safe.Meaning.meaning xs xsSafe input) = values
  induction values with
  | nil => exact (FirstOrder.List.encode_decode _).symm
  | cons y values holds =>
      show Safe.Meaning.meaning _ (Safe.lam (Safe.lam cellSafe)) input y (List.foldr _ _ values) = _
      rw [Safe.Values.lam_apply _ _ (Safe.lam cellSafe) input y,
        Safe.Values.lam_apply _ _ cellSafe (y, input),
        Safe.Rules.listCons_apply _ _ cellSafe (Safe.var _) (Safe.var _), Safe.Values.var_apply,
        Safe.Values.var_apply]
      simp only [Space.Types.lookup, Hom.comp_apply, Space.first, Space.second]
      rw [holds, FirstOrder.List.decode_encode]
      rfl

/-- A mapped list means the list's meaning with `f`'s meaning applied to each
element. -/
@[trust_claim] theorem map_apply {source : Syntax.Type.Ty}
    {f : Syntax.Core.Val (source :: context) element} {ys : Syntax.Core.Val context (.list source)}
    (safe : Safe (map f ys) Measure.Set.univ) (fSafe : Safe f Measure.Set.univ)
    (ysSafe : Safe ys Measure.Set.univ) (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (map f ys) safe input =
      FirstOrder.List.encode ((FirstOrder.List.decode (Safe.Meaning.meaning ys ysSafe input)).map
        fun y => Safe.Meaning.meaning f fSafe (y, input)) := by
  have cellSafe : Safe
      (Syntax.Core.Phrase.listCons (f.weaken (.list element))
        (Syntax.Core.Phrase.var Syntax.Core.Var.head) :
        Syntax.Core.Val (.list element :: source :: context) (.list element))
      Measure.Set.univ := Safe.listCons (Safe.rename f _ fSafe) (Safe.var _)
  refine (Safe.Values.listFold_apply _ _ _ safe (Safe.lam (Safe.lam cellSafe)) Safe.listNil ysSafe
      input).trans
    ?_
  generalize FirstOrder.List.decode (Safe.Meaning.meaning ys ysSafe input) = values
  induction values with
  | nil => exact Safe.Rules.listNil_apply _ _
  | cons y values holds =>
      show Safe.Meaning.meaning _ (Safe.lam (Safe.lam cellSafe)) input y (List.foldr _ _ values) = _
      rw [Safe.Values.lam_apply _ _ (Safe.lam cellSafe) input y,
        Safe.Values.lam_apply _ _ cellSafe (y, input),
        Safe.Rules.listCons_apply _ _ cellSafe (Safe.rename f _ fSafe) (Safe.var _),
        Safe.Values.var_apply]
      simp only [Space.Types.lookup, Space.first]
      rw [holds, FirstOrder.List.decode_encode]
      exact congrArg (fun head => FirstOrder.List.encode (head :: _))
        (Safe.Meaning.rename_at f fSafe (Syntax.Binding.Renaming.weaken _) (Safe.rename f _ fSafe) _
          (y, input) fun _ => rfl)

/-- Host values as a runtime list are safe when each value is. -/
@[trust_claim] theorem ofList_safe :
    {ys : List (Syntax.Core.Val context element)} →
      (∀ y ∈ ys, Safe y Measure.Set.univ) →
      Safe (FirstOrder.Fold.ofList ys) Measure.Set.univ
  | [], _ => Safe.listNil
  | y :: _, valuesSafe =>
      Safe.listCons (valuesSafe y (List.mem_cons_self ..))
        (ofList_safe fun z member => valuesSafe z (List.mem_cons_of_mem _ member))

/-- A list of host-indexed values holds each value at the point, in order. -/
@[trust_claim] theorem ofList_map_apply {input : Type}
    (value : input → Syntax.Core.Val context element)
    (point : (Space.Types.environment context).Carrier) :
    (inputs : List input) →
      (valuesSafe : ∀ y ∈ inputs.map value, Safe y Measure.Set.univ) →
      Safe.Meaning.meaning (FirstOrder.Fold.ofList (inputs.map value)) (ofList_safe valuesSafe)
          point =
        FirstOrder.List.encode (inputs.attach.map fun y =>
          Safe.Meaning.meaning (value y.1) (valuesSafe _ (List.mem_map_of_mem y.2)) point)
  | [], _ => Safe.Rules.listNil_apply _ _
  | y :: ys, valuesSafe => by
      have tail := ofList_map_apply value point ys fun z member =>
        valuesSafe z (List.mem_cons_of_mem _ member)
      refine (Safe.Rules.listCons_apply _ _ _ (valuesSafe _ (List.mem_cons_self ..))
          (ofList_safe fun z member => valuesSafe z (List.mem_cons_of_mem _ member)) point).trans
        ?_
      rw [tail, FirstOrder.List.decode_encode, List.attach_cons]
      apply congrArg FirstOrder.List.encode
      refine List.cons_eq_cons.mpr ⟨rfl, ?_⟩
      rw [List.map_map]
      exact congrArg (List.map · _) (funext fun ⟨_, _⟩ => rfl)

/-- `rest_cons` at the s-finite grade, where the embedding is the identity. -/
theorem rest_cons_sfin (step : Syntax.Core.Code (element :: state :: context) .sfin state)
    (stepSafe : Safe step Measure.Set.univ) (input : (Space.Types.environment context).Carrier)
    (y : (Space.Types.space element).Carrier) (ys : List (Space.Types.space element).Carrier)
    (point : (Space.Types.space state).Carrier) :
    Rule.Fold.rest step stepSafe input (y :: ys) point =
      SFinite.bind (Safe.Meaning.meaning step stepSafe (y, point, input))
        (Rule.Fold.rest step stepSafe input ys) :=
  rfl

/-- The code after a fold, read as a kernel of the fold's state. -/
@[trust_claim] noncomputable def afterKernel {other : Syntax.Type.Ty}
    (after : Syntax.Core.Code (state :: context) grade other)
    (afterSafe : Safe after Measure.Set.univ) (input : (Space.Types.environment context).Carrier) :
    Hom (Space.Types.space state) (SFinite.object (Space.Types.space other)) :=
  Hom.comp (Space.Monad.Laws.embed grade (Space.Types.space other))
    (Hom.comp (Safe.Meaning.meaning after afterSafe)
      (Space.pair (Hom.identity (Space.Types.space state)) (Hom.constant _ _ input)))

end Fold

/-- A case split whose scrutinee and branches are safe everywhere is safe
everywhere. -/
theorem sumCases_safe_everywhere {context : Syntax.Core.Ctx} {left right : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    {scrutinee : Syntax.Core.Phrase context (.val (.sum left right))}
    {first : Syntax.Core.Phrase (left :: context) (.code grade result)}
    {second : Syntax.Core.Phrase (right :: context) (.code grade result)}
    (scrutineeSafe : Safe scrutinee Measure.Set.univ) (firstSafe : Safe first Measure.Set.univ)
    (secondSafe : Safe second Measure.Set.univ) :
    Safe (Syntax.Core.Phrase.sumCases scrutinee first second) Measure.Set.univ :=
  Safe.sumCases scrutineeSafe (Safe.safe_restrict first (fun _ _ => trivial) firstSafe)
    (Safe.safe_restrict second (fun _ _ => trivial) secondSafe)

/-- A return everywhere is the Dirac law of its value's meaning. -/
theorem ret_everywhere {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (value : Syntax.Core.Phrase context (.val ty))
    (safe : Safe (Syntax.Core.Phrase.ret value) Measure.Set.univ)
    (point : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (Syntax.Core.Phrase.ret value) safe point =
      Space.Monad.Laws.unit .prob _ (Safe.Meaning.meaning value safe.ret_value point) :=
  Safe.Rules.ret_everywhere_of value safe safe.ret_value point

/-- Extending a kernel after a return applies the kernel to the returned value. -/
theorem extend_ret_apply {context : Syntax.Core.Ctx} {first result : Syntax.Type.Ty}
    {codomain : Space SFinite.realSource}
    (value : Syntax.Core.Phrase (first :: context) (.val result))
    (safe : Safe (Syntax.Core.Phrase.ret value) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier)
    (kernel : Hom (Space.Types.space result) (SFinite.object codomain))
    (point : (Space.Types.space first).Carrier) :
    Hom.comp (SFinite.extend kernel)
        (Hom.comp (Space.Monad.Laws.embed .prob (Space.Types.space result))
          (Hom.comp (Safe.Meaning.meaning (Syntax.Core.Phrase.ret value) safe)
            (Space.pair (Hom.identity _) (Hom.constant _ _ input))))
        point = kernel (Safe.Meaning.meaning value safe.ret_value (point, input)) := by
  show SFinite.bind
      (Space.Monad.Laws.embed .prob (Space.Types.space result)
        (Safe.Meaning.meaning (Syntax.Core.Phrase.ret value) safe (point, input)))
      kernel = _
  rw [ret_everywhere, Space.Laws.embed_unit, SFinite.pure_bind]

/-- At the s-finite grade a bind everywhere binds the source's law against the
continuation's at each binder value. -/
theorem bind_sfin_everywhere {context : Syntax.Core.Ctx} {first result : Syntax.Type.Ty}
    (source : Syntax.Core.Phrase context (.code .sfin first))
    (body : Syntax.Core.Phrase (first :: context) (.code .sfin result))
    (safe : Safe (Syntax.Core.Phrase.bind source body) Measure.Set.univ)
    (sourceSafe : Safe source Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (Syntax.Core.Phrase.bind source body) safe input =
      SFinite.bind (Safe.Meaning.meaning source sourceSafe input)
        (Hom.comp (Safe.Meaning.meaning body bodySafe)
          (Space.pair (Hom.identity (Space.Types.space first)) (Hom.constant _ _ input))) :=
  Safe.Meaning.bind_embed_everywhere source body safe sourceSafe bodySafe input

variable {context : Syntax.Core.Ctx} {grade : Syntax.Type.Grade} {element state : Syntax.Type.Ty}

/-- The fold's law at the s-finite grade, where the embedding is the identity. -/
@[trust_claim] theorem foldM_sfin_apply (initial : Syntax.Core.Code context .sfin state)
    (step : Syntax.Core.Code (element :: state :: context) .sfin state)
    (ys : Syntax.Core.Val context (.list element))
    (safe : Safe (Syntax.Core.Code.foldM initial step ys) Measure.Set.univ)
    (initialSafe : Safe initial Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (ysSafe : Safe ys Measure.Set.univ) (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (Syntax.Core.Code.foldM initial step ys) safe input =
      SFinite.bind (Safe.Meaning.meaning initial initialSafe input)
        (Rule.Fold.rest step stepSafe input
          (FirstOrder.List.decode (Safe.Meaning.meaning ys ysSafe input))) :=
  Rule.foldM_embed initial step ys safe initialSafe stepSafe ysSafe input

/-- The empty list runs only the initial code. -/
@[trust_claim] theorem foldM_nil_apply (initial : Syntax.Core.Code context grade state)
    (step : Syntax.Core.Code (element :: state :: context) grade state)
    (safe : Safe (Syntax.Core.Code.foldM initial step .listNil) Measure.Set.univ)
    (initialSafe : Safe initial Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (Syntax.Core.Code.foldM initial step .listNil) safe input =
      Safe.Meaning.meaning initial initialSafe input :=
  Space.Monad.Laws.embed_injective grade (Space.Types.space state)
    ((Rule.foldM_embed initial step .listNil safe initialSafe stepSafe Safe.listNil input).trans
      (by rw [Safe.Rules.listNil_apply, FirstOrder.List.decode_encode]; exact SFinite.bind_unit _))

/-- A list with a head runs the step at the head, then the fold of the tail. -/
@[trust_claim] theorem foldM_cons_embed (initial : Syntax.Core.Code context grade state)
    (step : Syntax.Core.Code (element :: state :: context) grade state)
    (y : Syntax.Core.Val context element) (ys : Syntax.Core.Val context (.list element))
    (safe : Safe (Syntax.Core.Code.foldM initial step (.listCons y ys)) Measure.Set.univ)
    (initialSafe : Safe initial Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (ySafe : Safe y Measure.Set.univ) (ysSafe : Safe ys Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Space.Monad.Laws.embed grade (Space.Types.space state)
        (Safe.Meaning.meaning (Syntax.Core.Code.foldM initial step (.listCons y ys)) safe
          input) =
      SFinite.bind
        (SFinite.bind
          (Space.Monad.Laws.embed grade (Space.Types.space state)
            (Safe.Meaning.meaning initial initialSafe input))
          (Hom.comp
            (Hom.comp (Space.Monad.Laws.embed grade (Space.Types.space state))
              (Safe.Meaning.meaning step stepSafe))
            (Space.pair (Hom.constant _ _ (Safe.Meaning.meaning y ySafe input))
              (Space.pair (Hom.identity _) (Hom.constant _ _ input)))))
        (Rule.Fold.rest step stepSafe input
          (FirstOrder.List.decode (Safe.Meaning.meaning ys ysSafe input))) := by
  rw [Rule.foldM_embed initial step (.listCons y ys) safe initialSafe stepSafe
      (Safe.listCons ySafe ysSafe) input,
    Safe.Rules.listCons_apply y ys _ ySafe ysSafe input, FirstOrder.List.decode_encode,
    SFinite.bind_assoc]
  rfl

/-- Folds whose parts agree at every point agree. -/
@[trust_claim] theorem foldM_congr {initial initial' : Syntax.Core.Code context grade state}
    {step step' : Syntax.Core.Code (element :: state :: context) grade state}
    {ys ys' : Syntax.Core.Val context (.list element)}
    (safe : Safe (Syntax.Core.Code.foldM initial step ys) Measure.Set.univ)
    (safe' : Safe (Syntax.Core.Code.foldM initial' step' ys') Measure.Set.univ)
    (initialSafe : Safe initial Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (ysSafe : Safe ys Measure.Set.univ) (initialSafe' : Safe initial' Measure.Set.univ)
    (stepSafe' : Safe step' Measure.Set.univ) (ysSafe' : Safe ys' Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier)
    (initialEq : Safe.Meaning.meaning initial initialSafe input =
      Safe.Meaning.meaning initial' initialSafe' input)
    (stepEq : ∀ point,
      Safe.Meaning.meaning step stepSafe point = Safe.Meaning.meaning step' stepSafe' point)
    (ysEq : Safe.Meaning.meaning ys ysSafe input = Safe.Meaning.meaning ys' ysSafe' input) :
    Safe.Meaning.meaning (Syntax.Core.Code.foldM initial step ys) safe input =
      Safe.Meaning.meaning (Syntax.Core.Code.foldM initial' step' ys') safe' input := by
  refine Space.Monad.Laws.embed_injective grade (Space.Types.space state) ?_
  rw [Rule.foldM_embed initial step ys safe initialSafe stepSafe ysSafe input,
    Rule.foldM_embed initial' step' ys' safe' initialSafe' stepSafe' ysSafe' input, initialEq, ysEq]
  refine SFinite.bind_congr rfl fun point => ?_
  have rests : ∀ values point,
      Rule.Fold.rest step stepSafe input values point =
        Rule.Fold.rest step' stepSafe' input values point := by
    intro values
    induction values with
    | nil => exact fun _ => rfl
    | cons y values holds =>
        intro point
        rw [Rule.Fold.rest_cons, Rule.Fold.rest_cons, stepEq]
        exact SFinite.bind_congr rfl holds
  exact rests _ point

/-- A fold over an appended list folds the first list, then the second from the
state the first leaves. -/
@[trust_claim] theorem foldM_append (initial : Syntax.Core.Code context grade state)
    (step : Syntax.Core.Code (element :: state :: context) grade state)
    (xs ys : Syntax.Core.Val context (.list element)) (initialSafe : Safe initial Measure.Set.univ)
    (stepSafe : Safe step Measure.Set.univ) (xsSafe : Safe xs Measure.Set.univ)
    (ysSafe : Safe ys Measure.Set.univ) (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (Syntax.Core.Code.foldM initial step (FirstOrder.Fold.append xs ys))
        (Rule.Fold.foldM_safe initialSafe stepSafe (Fold.append_safe xsSafe ysSafe)) input =
      Safe.Meaning.meaning
        (Syntax.Core.Code.foldM (Syntax.Core.Code.foldM initial step xs) step ys)
        (Rule.Fold.foldM_safe (Rule.Fold.foldM_safe initialSafe stepSafe xsSafe) stepSafe ysSafe)
        input := by
  refine Space.Monad.Laws.embed_injective grade (Space.Types.space state) ?_
  rw [Rule.foldM_embed initial step _ _ initialSafe stepSafe (Fold.append_safe xsSafe ysSafe) input,
    Rule.foldM_embed (Syntax.Core.Code.foldM initial step xs) step ys _
      (Rule.Fold.foldM_safe initialSafe stepSafe xsSafe) stepSafe ysSafe input,
    Rule.foldM_embed initial step xs (Rule.Fold.foldM_safe initialSafe stepSafe xsSafe) initialSafe
      stepSafe xsSafe input,
    SFinite.bind_assoc, Fold.append_apply (Fold.append_safe xsSafe ysSafe) xsSafe ysSafe input,
    FirstOrder.List.decode_encode]
  exact SFinite.bind_congr rfl fun point => FirstOrder.Fold.kernel_append _ _ _ point

/-- A fold over a mapped list is the fold whose step reads the mapped element. -/
@[trust_claim] theorem foldM_map {source : Syntax.Type.Ty}
    (initial : Syntax.Core.Code context grade state)
    (step : Syntax.Core.Code (element :: state :: context) grade state)
    (f : Syntax.Core.Val (source :: context) element) (ys : Syntax.Core.Val context (.list source))
    (initialSafe : Safe initial Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (fSafe : Safe f Measure.Set.univ) (ysSafe : Safe ys Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (Syntax.Core.Code.foldM initial step (FirstOrder.Fold.map f ys))
        (Rule.Fold.foldM_safe initialSafe stepSafe (Fold.map_safe fSafe ysSafe)) input =
      Safe.Meaning.meaning
        (Syntax.Core.Code.foldM initial (step.subst (FirstOrder.Fold.mapSubst f)) ys)
        (Rule.Fold.foldM_safe initialSafe (Safe.subst step _ (Fold.mapSubst_safe fSafe) stepSafe)
          ysSafe)
        input := by
  refine Space.Monad.Laws.embed_injective grade (Space.Types.space state) ?_
  have substituted := Safe.subst step _ (Fold.mapSubst_safe (state := state) fSafe) stepSafe
  rw [Rule.foldM_embed initial step _ _ initialSafe stepSafe (Fold.map_safe fSafe ysSafe) input,
    Rule.foldM_embed initial (step.subst (FirstOrder.Fold.mapSubst f)) ys _ initialSafe substituted
      ysSafe input,
    Fold.map_apply (Fold.map_safe fSafe ysSafe) fSafe ysSafe input, FirstOrder.List.decode_encode]
  refine SFinite.bind_congr rfl fun point => ?_
  refine (congrArg
      (fun kernel : Hom (Space.Types.space state) (SFinite.object (Space.Types.space state)) =>
        kernel point)
      (FirstOrder.Fold.kernel_map (Rule.Fold.stepKernel step stepSafe input)
        (fun y => Safe.Meaning.meaning f fSafe (y, input)) _)).trans
    ?_
  refine FirstOrder.Fold.kernel_congr _
    (fun y _ current =>
      congrArg (Space.Monad.Laws.embed grade (Space.Types.space state))
        (Safe.Meaning.subst_at step stepSafe (FirstOrder.Fold.mapSubst f) (Fold.mapSubst_safe fSafe)
          substituted _ _ fun boundVar => ?_).symm)
    point
  cases boundVar with
  | head => exact Safe.Meaning.rename_at f fSafe _ _ _ _ fun boundVar => by cases boundVar <;> rfl
  | tail boundVar =>
      refine (Safe.Values.var_apply _ _ _).trans ?_
      rfl

/-- Fusion: code after a fold is a fold from the code after the start, when the
code after commutes with each step, taking `step` to `step'`. -/
@[trust_claim] theorem foldM_fusion {other : Syntax.Type.Ty}
    (initial : Syntax.Core.Code context grade state)
    (step : Syntax.Core.Code (element :: state :: context) grade state)
    (after : Syntax.Core.Code (state :: context) grade other)
    (step' : Syntax.Core.Code (element :: other :: context) grade other)
    (ys : Syntax.Core.Val context (.list element)) (initialSafe : Safe initial Measure.Set.univ)
    (stepSafe : Safe step Measure.Set.univ) (afterSafe : Safe after Measure.Set.univ)
    (stepSafe' : Safe step' Measure.Set.univ) (ysSafe : Safe ys Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier)
    (commute : ∀ y,
      List.Mem y (FirstOrder.List.decode (Safe.Meaning.meaning ys ysSafe input)) →
        ∀ point,
          SFinite.bind
              (Space.Monad.Laws.embed grade (Space.Types.space state)
                (Safe.Meaning.meaning step stepSafe (y, point, input)))
              (Fold.afterKernel after afterSafe input) =
            SFinite.bind
              (Space.Monad.Laws.embed grade (Space.Types.space other)
                (Safe.Meaning.meaning after afterSafe (point, input)))
              (Rule.Fold.stepKernel step' stepSafe' input y)) :
    Safe.Meaning.meaning
        (Surface.Derived.Fold.seq (Syntax.Core.Code.foldM initial step ys) after)
        (Rule.Fold.seq_safe (Rule.Fold.foldM_safe initialSafe stepSafe ysSafe) afterSafe) input =
      Safe.Meaning.meaning
        (Syntax.Core.Code.foldM (Surface.Derived.Fold.seq initial after) step' ys)
        (Rule.Fold.foldM_safe (Rule.Fold.seq_safe initialSafe afterSafe) stepSafe' ysSafe)
        input := by
  refine Space.Monad.Laws.embed_injective grade (Space.Types.space other) ?_
  rw [Rule.Fold.seq_embed (Syntax.Core.Code.foldM initial step ys) after _
      (Rule.Fold.foldM_safe initialSafe stepSafe ysSafe) afterSafe input,
    Rule.foldM_embed initial step ys _ initialSafe stepSafe ysSafe input,
    Rule.foldM_embed (Surface.Derived.Fold.seq initial after) step' ys _
      (Rule.Fold.seq_safe initialSafe afterSafe) stepSafe' ysSafe input,
    Rule.Fold.seq_embed initial after _ initialSafe afterSafe input, SFinite.bind_assoc,
    SFinite.bind_assoc]
  exact SFinite.bind_congr rfl fun point =>
    FirstOrder.Fold.kernel_fusion (Fold.afterKernel after afterSafe input)
      (Rule.Fold.stepKernel step' stepSafe' input) (Rule.Fold.stepKernel step stepSafe input) _
      commute point

end RePPL.Ch.Meaning.Fold.Laws
