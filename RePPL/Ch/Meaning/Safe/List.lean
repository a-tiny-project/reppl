module

import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Safe.Substitution
public import RePPL.Ch.Meaning.Safe.Compare
public import RePPL.Ch.Meaning.FirstOrder.List
public import RePPL.Ch.Surface.Derived.List
public import RePPL.Ch.Meaning.Safe.Constructor
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.List

open Probability Probability.QuasiBorel

variable {context : Syntax.Core.Ctx} {region : Region context}

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.listNil {element : Syntax.Type.Ty} :
    Safe (Syntax.Core.Phrase.listNil (context := context) (element := element)) region :=
  Safe.roll (Safe.inl Safe.unit)

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.listCons {element : Syntax.Type.Ty}
    {head : Syntax.Core.Val context element} {tail : Syntax.Core.Val context (.list element)}
    (headSafe : Safe head region) (tailSafe : Safe tail region) :
    Safe (Syntax.Core.Phrase.listCons head tail) region :=
  Safe.roll (Safe.inr (Safe.pair headSafe tailSafe))

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.listCons_head {element : Syntax.Type.Ty}
    {head : Syntax.Core.Val context element} {tail : Syntax.Core.Val context (.list element)}
    (safe : Safe (Syntax.Core.Phrase.listCons head tail) region) : Safe head region :=
  Safe.pair_first (Safe.inr_child (Safe.roll_child safe))

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.listCons_tail {element : Syntax.Type.Ty}
    {head : Syntax.Core.Val context element} {tail : Syntax.Core.Val context (.list element)}
    (safe : Safe (Syntax.Core.Phrase.listCons head tail) region) : Safe tail region :=
  Safe.pair_second (Safe.inr_child (Safe.roll_child safe))

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.listView {element : Syntax.Type.Ty}
    {child : Syntax.Core.Val context (.list element)} (childSafe : Safe child region) :
    Safe (Syntax.Core.Phrase.listView child) region :=
  Safe.unroll childSafe

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.listView_child {element : Syntax.Type.Ty}
    {child : Syntax.Core.Val context (.list element)}
    (safe : Safe (Syntax.Core.Phrase.listView child) region) : Safe child region :=
  Safe.unroll_child safe

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.listFold {element result : Syntax.Type.Ty}
    {step : Syntax.Core.Val context (.arrow element (.arrow result result))}
    {initial : Syntax.Core.Val context result} {values : Syntax.Core.Val context (.list element)}
    (stepSafe : Safe step region) (initialSafe : Safe initial region)
    (valuesSafe : Safe values region) :
    Safe (Syntax.Core.Phrase.listFold step initial values) region := by
  have first :=
    (Substitution.weaken_safe values (bound := .arrow element (.arrow result result))
      (extended := region.extend _) (fun _ member => member) valuesSafe).1
  have second :=
    (Substitution.weaken_safe (values.weaken (.arrow element (.arrow result result)))
      (bound := result) (extended := (region.extend _).extend _) (fun _ member => member) first).1
  refine Safe.app (Safe.app (Safe.lamOn (Safe.lamOn (Safe.fold ?_ second))) stepSafe) initialSafe
  exact Safe.lamOn (Safe.valueSumCasesOn (Safe.var _) (Safe.var _)
    (Safe.app (Safe.app (Safe.var _) (Safe.projectFirst (Safe.var _)))
      (Safe.projectSecond (Safe.var _))))

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.listFold_step {element result : Syntax.Type.Ty}
    {step : Syntax.Core.Val context (.arrow element (.arrow result result))}
    {initial : Syntax.Core.Val context result} {values : Syntax.Core.Val context (.list element)}
    (safe : Safe (Syntax.Core.Phrase.listFold step initial values) region) : Safe step region :=
  Safe.app_argument (Safe.app_function safe)

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.listFold_initial
    {element result : Syntax.Type.Ty}
    {step : Syntax.Core.Val context (.arrow element (.arrow result result))}
    {initial : Syntax.Core.Val context result} {values : Syntax.Core.Val context (.list element)}
    (safe : Safe (Syntax.Core.Phrase.listFold step initial values) region) : Safe initial region :=
  Safe.app_argument safe

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.listFold_values
    {element result : Syntax.Type.Ty}
    {step : Syntax.Core.Val context (.arrow element (.arrow result result))}
    {initial : Syntax.Core.Val context result} {values : Syntax.Core.Val context (.list element)}
    (safe : Safe (Syntax.Core.Phrase.listFold step initial values) region) :
    Safe values region := by
  have first :=
    (Substitution.weaken_safe initial (bound := .arrow element (.arrow result result))
      (extended := region.extend _) (fun _ member => member) safe.listFold_initial).1
  have second :=
    (Substitution.weaken_safe_reflect (values.weaken (.arrow element (.arrow result result)))
      (region := region.extend _) (extended := (region.extend _).extend _) (initial.weaken _) first
      (fun point => point.property)
      (Safe.fold_tree
        (Safe.lam_body (Safe.lam_body (Safe.app_function (Safe.app_function safe)))))).1
  exact (Substitution.weaken_safe_reflect values step safe.listFold_step
    (fun point => point.property) second).1

private def foldAlgebraValue {context : Syntax.Core.Ctx} {element result : Syntax.Type.Ty} :
    Syntax.Core.Val (result :: .arrow element (.arrow result result) :: context)
      (Syntax.Type.Ty.algebra (Syntax.List.Declaration.fields element) [result]) :=
  ch% step, initial ⊢ fun (layer : .sum .unit (.product element result)) =>
    match layer with
    | inl empty => initial
    | inr entry => step entry.1 entry.2

private theorem foldAlgebraOn_apply {element result : Syntax.Type.Ty}
    {region : Region (result :: .arrow element (.arrow result result) :: context)}
    (safe : Safe (foldAlgebraValue (element := element) (result := result)) region)
    (point : region.space.Carrier) :
    meaningOn foldAlgebraValue region safe point =
      FirstOrder.List.algebra point.val.2.1 point.val.1 := by
  apply Hom.ext
  intro layer
  refine (lamOn_apply _ safe safe.lam_body point layer).trans ?_
  refine (valueSumCasesOn_apply _ _ _ safe.lam_body safe.lam_body.valueSumCases_scrutinee
      safe.lam_body.valueSumCases_first safe.lam_body.valueSumCases_second _).trans
    ?_
  refine (Region.cases_sumCases (globalTag := Space.Types.lookup .head)
      (globalLeft := Space.Types.lookup (.tail (.tail .head)))
      (globalRight := Hom.comp (Space.evaluate _ _)
        (Space.pair
          (Hom.comp (Space.evaluate _ _)
            (Space.pair (Space.Types.lookup (.tail (.tail (.tail .head))))
              (Hom.comp (Space.first _ _) (Space.Types.lookup .head))))
          (Hom.comp (Space.second _ _) (Space.Types.lookup .head))))
      _ (varOn_apply _ _ _) (fun inner => varOn_apply _ _ inner) (fun inner => by
        have secondSafe := safe.lam_body.valueSumCases_second
        erw [appOn_apply _ _ _ (Safe.app_function secondSafe) (Safe.app_argument secondSafe),
          appOn_apply _ _ _ (Safe.app_function (Safe.app_function secondSafe))
            (Safe.app_argument (Safe.app_function secondSafe)),
          projectFirstOn_apply _ _ (Safe.projectFirst_child (Safe.app_argument (Safe.app_function secondSafe))),
          projectSecondOn_apply _ _ (Safe.projectSecond_child (Safe.app_argument secondSafe)),
          varOn_apply, varOn_apply]
        rfl)).trans ?_
  rw [Space.Operations.sumCases_apply]
  cases layer <;> rfl

@[trust_claim] theorem listFoldOn_apply {element result : Syntax.Type.Ty}
    (step : Syntax.Core.Val context (.arrow element (.arrow result result)))
    (initial : Syntax.Core.Val context result) (values : Syntax.Core.Val context (.list element))
    (safe : Safe (Syntax.Core.Phrase.listFold step initial values) region)
    (stepSafe : Safe step region) (initialSafe : Safe initial region)
    (valuesSafe : Safe values region) (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.listFold step initial values) region safe point =
      (FirstOrder.List.decode (meaningOn values region valuesSafe point)).foldr
        (fun head rest => meaningOn step region stepSafe point head rest)
        (meaningOn initial region initialSafe point) := by
  let firstRegion := region.extend (.arrow element (.arrow result result))
  let secondRegion := firstRegion.extend result
  have first :=
    Substitution.weaken_safe values (extended := firstRegion) (fun _ member => member) valuesSafe
  have second := Substitution.weaken_safe (values.weaken (.arrow element (.arrow result result)))
    (extended := secondRegion) (fun _ member => member) first.1
  let inner : secondRegion.space.Carrier :=
    ⟨(meaningOn initial region initialSafe point,
        (meaningOn step region stepSafe point, point.val)),
      point.property⟩
  have treeEqual : meaningOn ((values.weaken (.arrow element (.arrow result result))).weaken result)
        secondRegion second.1 inner = meaningOn values region valuesSafe point :=
    (second.2 inner).trans (first.2 _)
  have bodySafe := Safe.lam_body (Safe.lam_body (Safe.app_function (Safe.app_function safe)))
  have algebraSafe : Safe (foldAlgebraValue (element := element) (result := result)) secondRegion :=
    Safe.fold_algebra bodySafe
  have reading : meaningOn (Syntax.Core.Phrase.listFold step initial values) region safe point =
      Space.Data.fold (Syntax.List.Declaration.fields element) [result] 0
        (meaningOn ((values.weaken (.arrow element (.arrow result result))).weaken result)
            secondRegion second.1 inner,
          meaningOn foldAlgebraValue secondRegion algebraSafe inner) := by
    refine (appOn_apply _ _ safe (Safe.app_function safe) initialSafe point).trans ?_
    rw [appOn_apply _ _ (Safe.app_function safe) (Safe.app_function (Safe.app_function safe))
        stepSafe point,
      lamOn_apply _ _ (Safe.lam_body (Safe.app_function (Safe.app_function safe))) point]
    exact (lamOn_apply _ _ bodySafe _ _).trans
      (foldOn_apply _ _ bodySafe algebraSafe second.1 inner)
  rw [reading, treeEqual, foldAlgebraOn_apply]
  exact FirstOrder.List.fold_decode _ _ _

@[trust_claim] theorem listNilOn_apply {element : Syntax.Type.Ty}
    (safe : Safe (Syntax.Core.Phrase.listNil (context := context) (element := element)) region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.listNil (context := context) (element := element)) region safe
        point = FirstOrder.List.encode [] := by
  rw [FirstOrder.List.encode_nil]
  refine (Constructor.construct_apply (fields := Syntax.List.Declaration.fields element)
      (region := region) 0 0 (by change 0 < 2; decide) .unit safe Safe.unit point).trans
    ?_
  change Space.Data.roll (Syntax.List.Declaration.fields element) 0
    (.inl (meaningOn (.unit : Syntax.Core.Val context .unit) region Safe.unit point)) = _
  rw [unitOn_apply]
  apply congrArg (Tree.node (signature := Syntax.List.Schema.signature)
    (Field := fun sort ctor =>
      (Space.Types.Fields.fieldSpace (Syntax.List.Declaration.fields element) sort
        ctor.val).Carrier)
    (sort := 0) ⟨0, by decide⟩ ())
  funext index
  exact index.elim0

@[trust_claim] theorem listConsOn_apply {element : Syntax.Type.Ty}
    (head : Syntax.Core.Val context element) (tail : Syntax.Core.Val context (.list element))
    (safe : Safe (Syntax.Core.Phrase.listCons head tail) region) (headSafe : Safe head region)
    (tailSafe : Safe tail region) (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.listCons head tail) region safe point =
      FirstOrder.List.encode (meaningOn head region headSafe point ::
        FirstOrder.List.decode (meaningOn tail region tailSafe point)) := by
  rw [FirstOrder.List.encode_cons, FirstOrder.List.encode_decode]
  refine (Constructor.construct_apply (fields := Syntax.List.Declaration.fields element)
      (region := region) 0 1
      (by change 1 < 2; decide) (.pair head tail) safe (Safe.pair headSafe tailSafe) point).trans
    ?_
  change Space.Data.roll (Syntax.List.Declaration.fields element) 0
    (.inr (meaningOn (.pair head tail) region (Safe.pair headSafe tailSafe) point)) = _
  rw [pairOn_apply _ _ _ headSafe tailSafe]
  apply congrArg (Tree.node (signature := Syntax.List.Schema.signature)
    (Field := fun sort ctor =>
      (Space.Types.Fields.fieldSpace (Syntax.List.Declaration.fields element) sort
        ctor.val).Carrier)
    (sort := 0) ⟨1, by decide⟩ (meaningOn head region headSafe point))
  funext index
  cases index with
  | mk index bound =>
      cases index with
      | zero => rfl
      | succ index =>
          change index + 1 < 1 at bound
          omega

@[trust_claim] theorem listViewOn_apply {element : Syntax.Type.Ty}
    (child : Syntax.Core.Val context (.list element))
    (safe : Safe (Syntax.Core.Phrase.listView child) region) (childSafe : Safe child region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.listView child) region safe point =
      match FirstOrder.List.decode (meaningOn child region childSafe point) with
      | [] => Sum.inl ()
      | head :: tail => Sum.inr (head, FirstOrder.List.encode tail) :=
  (unrollOn_apply child safe childSafe point).trans (FirstOrder.List.unroll_decode _)

end RePPL.Ch.Meaning.Safe.List
