module
import RePPL.Ch.Meaning.Safe.Tactic
public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Syntax.EvalSimp
public import RePPL.Ch.Syntax.Core

public import Examples.Studies.CollapsedFilter.Support.Block
public import RePPL.Ch.Meaning.Fold.Laws
public import RePPL.Ch.Meaning.Safe.Relation
public import RePPL.Ch.Surface.Derived.ListLaw
public import RePPL.Ch.Meaning.Measurable.Substitution
import RePPL.Ch.Surface.Notation

@[expose] public section

set_option compiler.relaxedMetaCheck true
set_option autoImplicit false

namespace Examples.Studies.CollapsedFilter.Support.Assignment

open Examples.Studies.CollapsedFilter.Support
open RePPL.Ch RePPL.Ch.Meaning RePPL.Ch.Meaning.FirstOrder.MemoCache RePPL.Ch.Meaning.FirstOrder.MemoProduct RePPL.Ch.Meaning.FirstOrder.ProductRead RePPL.Ch.Meaning.FirstOrder.Values RePPL.Ch.Meaning.Fold.Laws RePPL.Ch.Meaning.Fold.Rule RePPL.Ch.Meaning.Measurable.Evidence RePPL.Ch.Meaning.Memo.Cache RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Safe.Cast RePPL.Ch.Meaning.Safe.Compare RePPL.Ch.Meaning.Safe.Equations RePPL.Ch.Meaning.Safe.FirstOrder RePPL.Ch.Meaning.Safe.List RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Safe.Normalize RePPL.Ch.Meaning.Safe.Promote RePPL.Ch.Meaning.Safe.Region RePPL.Ch.Meaning.Safe.Relation RePPL.Ch.Meaning.Safe.Rules RePPL.Ch.Meaning.Safe.Substitution RePPL.Ch.Meaning.Safe.Tactic RePPL.Ch.Meaning.Safe.TacticAttr RePPL.Ch.Meaning.Safe.Values RePPL.Ch.Meaning.Space.Atoms RePPL.Ch.Meaning.Space.Countable RePPL.Ch.Meaning.Space.Laws RePPL.Ch.Meaning.Space.Memo RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.Space.Operations RePPL.Ch.Meaning.Space.Primitive RePPL.Ch.Meaning.Space.Relation RePPL.Ch.Meaning.Space.Renaming RePPL.Ch.Meaning.Space.Support RePPL.Ch.Meaning.Space.Tensor RePPL.Ch.Meaning.Space.Traversal RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Space.Values RePPL.Ch.Surface.Derived.Fold RePPL.Ch.Surface.Derived.Retry RePPL.Ch.Surface.Derived.RetryWithin RePPL.Ch.Meaning.Space.Comparison
open Probability.Measure (Set)

variable {n : Nat}

def itemCoordinates {current : Syntax.Core.Ctx} (n : Nat) :
    Syntax.Core.Val current (.list (.index [n])) :=
  FirstOrder.Fold.ofList ((Syntax.Type.Shape.enumerate [n]).map (fun (item : Syntax.Type.Shape.Index
    [n]) =>
      let coordinate := item.1
      (ch% coordinate : Syntax.Core.Val current (.index [n]))))

theorem itemCoordinates_safe {current : Syntax.Core.Ctx} (n : Nat) :
    Safe (itemCoordinates (current := current) n) Set.univ := by
  apply Fold.ofList_safe
  intro value member
  obtain ⟨_, _, same⟩ := List.mem_map.mp member
  subst same
  exact Safe.literal _ _

theorem itemCoordinates_pure {current : Syntax.Core.Ctx} (n : Nat) :
    Syntax.Core.Pure (itemCoordinates (current := current) n) := by
  have all : ∀ coordinates : List (Syntax.Type.Shape.Index [n]),
      Syntax.Core.Pure (FirstOrder.Fold.ofList (coordinates.map
        (fun item => (.literal (.index [n]) item : Syntax.Core.Val current (.index [n]))))) := by
    intro coordinates
    induction coordinates with
    | nil => rfl
    | cons item coordinates ih => exact ih
  exact all _

theorem itemCoordinates_apply {current : Syntax.Core.Ctx} (n : Nat)
    (input : (environment current).Carrier) :
    meaning (itemCoordinates (current := current) n) (itemCoordinates_safe n) input =
      FirstOrder.List.encode (element := .index [n])
        ((List.finRange n).map (fun item => (item, ()))) := by
  have all : ∀ (coordinates : List (Syntax.Type.Shape.Index [n]))
      (reading : Safe
        (FirstOrder.Fold.ofList (coordinates.map
          (fun item => (.literal (.index [n]) item : Syntax.Core.Val current (.index [n])))))
        Set.univ),
      meaning
          (FirstOrder.Fold.ofList (coordinates.map
            (fun item => (.literal (.index [n]) item : Syntax.Core.Val current (.index [n])))))
          reading input = FirstOrder.List.encode (element := .index [n]) coordinates := by
    intro coordinates
    induction coordinates with
    | nil => intro reading; exact listNil_apply reading input
    | cons item coordinates ih =>
        intro reading
        refine (listCons_apply _ _ reading (Safe.literal _ _) (Fold.ofList_safe
              fun value member => by
                obtain ⟨_, _, same⟩ := List.mem_map.mp member
                subst same
                exact Safe.literal _ _) input).trans ?_
        rw [ih, FirstOrder.List.decode_encode]
        exact congrArg
          (fun value => FirstOrder.List.encode (element := .index [n]) (value :: coordinates))
          (literal_apply _ _ _ _)
  have flatten : ∀ coordinates : List (Fin n),
      coordinates.flatMap (fun item => [(item, ())]) =
        coordinates.map (fun item => (item, ())) := by
    intro coordinates
    induction coordinates with
    | nil => rfl
    | cons item coordinates ih => exact congrArg (List.cons (item, ())) ih
  exact (all _ _).trans
    (congrArg (FirstOrder.List.encode (element := .index [n])) (flatten (List.finRange n)))

variable {m : Nat}

ch def itemPrecedes {n m : Nat} (left : Fin [n]) (right : Fin [m]) : 𝔹 :=
  match left - right with
  | inside difference => false
  | below deficit => true
  | above surplus => false

theorem itemPrecedes_safe : Safe (itemPrecedes (n := n) (m := m)) Set.univ :=
  Safe.of_pure rfl (region := _)

private theorem closed_related {ty : Syntax.Type.Ty} (value : Syntax.Core.Val [] ty)
    (pure : Syntax.Core.Pure value) (safe : Safe value Set.univ) :
    Related ty (meaning value safe ()) (value.eval Carrier.Base.base pure ()) := by
  rw [meaning_apply]
  exact meaningOn_related value pure Set.univ safe ⟨(), trivial⟩ () trivial

private theorem itemPrecedes_eval (pure : Syntax.Core.Pure (itemPrecedes (n := n) (m := m)))
    (closed : Syntax.Core.Env Carrier.Base.base []) (left : Syntax.Type.Shape.Index [n])
    (right : Syntax.Type.Shape.Index [m]) :
    (itemPrecedes (n := n) (m := m)).eval Carrier.Base.base pure closed left right =
      decide (left.1.val < right.1.val) := by
  cases closed
  by_cases inside : right.1.val ≤ left.1.val
  · simp [itemPrecedes, phrase_eval, Syntax.Core.Var.get, Syntax.Core.LiteralForm.denote,
      Syntax.Core.IndexArith.eval, inside, Nat.not_lt_of_ge inside]
  · simp [itemPrecedes, phrase_eval, Syntax.Core.Var.get, Syntax.Core.LiteralForm.denote,
      Syntax.Core.IndexArith.eval, inside, Nat.lt_of_not_ge inside]

theorem itemPrecedes_apply (left : Syntax.Type.Shape.Index [n])
    (right : Syntax.Type.Shape.Index [m]) :
    meaning (itemPrecedes (n := n) (m := m)) itemPrecedes_safe () left right =
      decide (left.1.val < right.1.val) :=
  (closed_related (itemPrecedes (n := n) (m := m)) rfl itemPrecedes_safe left left rfl right right
      rfl).trans
    (itemPrecedes_eval rfl () left right)

theorem coordinates_filter_lt (count : Nat) :
    (List.finRange n).filter (fun item => decide (item.val < count)) =
      (List.finRange n).take count := by
  have before : ((List.finRange n).take count).filter (fun item => decide (item.val < count)) =
      (List.finRange n).take count := by
    apply List.filter_eq_self.mpr
    intro item member
    obtain ⟨index, bound, same⟩ := List.mem_take_iff_getElem.mp member
    subst same
    simp only [List.getElem_finRange, Fin.val_cast, decide_eq_true_eq]
    omega
  have after : ((List.finRange n).drop count).filter (fun item => decide (item.val < count)) =
      [] := by
    apply List.filter_eq_nil_iff.mpr
    intro item member
    obtain ⟨index, bound, same⟩ := List.mem_drop_iff_getElem.mp member
    subst same
    simp only [List.getElem_finRange, Fin.val_cast, decide_eq_true_eq]
    omega
  calc
    _ = (((List.finRange n).take count) ++ ((List.finRange n).drop count)).filter
        (fun item => decide (item.val < count)) := by rw [List.take_append_drop]
    _ = _ := by rw [List.filter_append, before, after, List.append_nil]

def earlierStep :
    Syntax.Core.Val [.index [m], .list (.index [n])]
      (.arrow (.index [n]) (.arrow (.list (.index [n])) (.list (.index [n])))) :=
  ch% items, limit ⊢ fun (item : Fin [n]) => fun (rest : List (Fin [n])) =>
    match (if itemPrecedes item limit then inl () else inr () : Unit ⊕ Unit) with
    | inl accepted => item :: rest
    | inr rejected => rest

private theorem earlierStep_pure : Syntax.Core.Pure (earlierStep (n := n) (m := m)) := rfl

def earlierBody : Syntax.Core.Val [.index [m], .list (.index [n])] (.list (.index [n])) :=
  ch% items, limit ⊢ foldr earlierStep [] items

private theorem earlierBody_pure : Syntax.Core.Pure (earlierBody (n := n) (m := m)) := rfl

attribute [local implicit_reducible] earlierStep earlierBody

def earlierItems {n m : Nat} :
    Syntax.Core.Val [] (.arrow (.list (.index [n])) (.arrow (.index [m]) (.list (.index [n])))) :=
  ch% fun (items : List (Fin [n])) => fun (limit : Fin [m]) => earlierBody

theorem earlierItems_pure : Syntax.Core.Pure (earlierItems (n := n) (m := m)) := rfl

theorem earlierItems_safe {current : Syntax.Core.Ctx} {item : Syntax.Core.Val current (.index [m])}
    (itemS : Safe item Set.univ) :
    Safe
      (.app
        (.app ((earlierItems (n := n) (m := m)).subst Syntax.Binding.Substitution.empty)
          (itemCoordinates n))
        item)
      Set.univ :=
  Safe.app
    (Safe.app
      (Safe.subst _ _ (fun boundVar => nomatch boundVar)
        (Safe.of_pure earlierItems_pure (region := _)))
      (itemCoordinates_safe n))
    itemS

theorem earlierItems_call_pure {current : Syntax.Core.Ctx}
    {item : Syntax.Core.Val current (.index [m])} (itemP : Syntax.Core.Pure item) :
    Syntax.Core.Pure (.app
      (.app ((earlierItems (n := n) (m := m)).subst Syntax.Binding.Substitution.empty)
        (itemCoordinates n))
      item) := by
  have closedP : Syntax.Core.Pure ((earlierItems (n := n) (m := m)).subst
    (Syntax.Binding.Substitution.empty : Syntax.Binding.Substitution [] current)) :=
    Syntax.Core.Phrase.admitted_subst _ (fun boundVar _ => nomatch boundVar) earlierItems_pure
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨closedP, itemCoordinates_pure n⟩, itemP⟩

private theorem closedFunction_apply {current : Syntax.Core.Ctx} {argument result : Syntax.Type.Ty}
    (function : Syntax.Core.Val [] (.arrow argument result)) (functionS : Safe function Set.univ)
    (value : Syntax.Core.Val current argument) (valueS : Safe value Set.univ)
    (callS : Safe (.app (function.subst Syntax.Binding.Substitution.empty) value) Set.univ)
    (input : (environment current).Carrier) :
    meaning (.app (function.subst Syntax.Binding.Substitution.empty) value) callS input =
      meaning function functionS () (meaning value valueS input) := by
  refine (app_apply _ _ callS callS.app_function valueS input).trans ?_
  exact congrArg (fun held => held (meaning value valueS input))
    (subst_at function functionS Syntax.Binding.Substitution.empty (fun boundVar => nomatch boundVar)
      callS.app_function input () (fun boundVar => nomatch boundVar))

theorem itemPrecedes_call_apply {current : Syntax.Core.Ctx}
    {left : Syntax.Core.Val current (.index [n])} {right : Syntax.Core.Val current (.index [m])}
    (leftS : Safe left Set.univ) (rightS : Safe right Set.univ)
    (callS : Safe
      (.app (.app ((itemPrecedes (n := n) (m := m)).subst Syntax.Binding.Substitution.empty) left)
        right)
      Set.univ)
    (input : (environment current).Carrier) :
    meaning
        (.app (.app ((itemPrecedes (n := n) (m := m)).subst Syntax.Binding.Substitution.empty) left)
          right)
        callS input =
      decide ((meaning left leftS input).1.val < (meaning right rightS input).1.val) := by
  refine (app_apply _ _ callS callS.app_function rightS input).trans ?_
  have closed := closedFunction_apply (itemPrecedes (n := n) (m := m)) itemPrecedes_safe left leftS
    callS.app_function input
  exact (congrArg
      (fun function : (Space.Types.space (.arrow (.index [m]) .bool)).Carrier =>
        function (meaning right rightS input))
      closed).trans
    (itemPrecedes_apply _ _)

private theorem indexNil_pure {current : Syntax.Core.Ctx} :
    Syntax.Core.Pure (Syntax.Core.Val.listNil : Syntax.Core.Val current (.list (.index [n]))) :=
  Surface.Derived.List.nilValue_pure rfl

private theorem indexNil_eval {current : Syntax.Core.Ctx}
    (pure : Syntax.Core.Pure
      (Syntax.Core.Val.listNil : Syntax.Core.Val current (.list (.index [n]))))
    (input : Syntax.Core.Env Carrier.Base.base current) :
    (Syntax.Core.Val.listNil : Syntax.Core.Val current (.list (.index [n]))).eval Carrier.Base.base
        pure input = Surface.Derived.ListLaw.denoteEncode Carrier.Base.base (.index [n]) [] :=
  Surface.Derived.ListLaw.eval_nilValue Carrier.Base.base pure input

private theorem indexCons_eval {current : Syntax.Core.Ctx}
    (pure : Syntax.Core.Pure (Syntax.Core.Val.listCons (.var (.tail (.tail .head)))
      (.var (.tail .head)) :
      Syntax.Core.Val (.unit :: .list (.index [n]) :: .index [n] :: current) (.list (.index [n]))))
    (payload : Unit) (rest : (Syntax.Type.Ty.list (.index [n])).denote Carrier.Base.base)
    (head : Syntax.Type.Shape.Index [n]) (input : Syntax.Core.Env Carrier.Base.base current) :
    (Syntax.Core.Val.listCons (.var (.tail (.tail .head))) (.var (.tail .head)) : Syntax.Core.Val
          (.unit :: .list (.index [n]) :: .index [n] :: current) (.list (.index [n]))).eval
        Carrier.Base.base pure (payload, rest, head, input) =
      Surface.Derived.ListLaw.denoteEncode Carrier.Base.base (.index [n])
        (head :: Surface.Derived.ListLaw.denoteDecode Carrier.Base.base (.index [n]) rest) := by
  refine (Surface.Derived.ListLaw.eval_consValue Carrier.Base.base
      (context := .unit :: .list (.index [n]) :: .index [n] :: current) (element := .index [n])
      (head := .var (.tail (.tail .head))) (tail := .var (.tail .head))
      (Surface.Derived.List.consValue_pure (by rfl) (by rfl)) (payload, rest, head, input)).trans
    ?_
  simp only [phrase_eval, Syntax.Core.Var.get]

theorem earlierItems_eval (coordinates : List (Syntax.Type.Shape.Index [n]))
    (item : Syntax.Type.Shape.Index [m]) :
    (earlierItems (n := n) (m := m)).eval Carrier.Base.base earlierItems_pure ()
        (Surface.Derived.ListLaw.denoteEncode Carrier.Base.base (.index [n]) coordinates) item =
      Surface.Derived.ListLaw.denoteEncode Carrier.Base.base (.index [n])
        (coordinates.filter (fun other => decide (other.1.val < item.1.val))) := by
  change (Syntax.Core.Phrase.lam (Syntax.Core.Phrase.lam earlierBody)).eval Carrier.Base.base earlierItems_pure ()
    (Surface.Derived.ListLaw.denoteEncode Carrier.Base.base (.index [n]) coordinates) item = _
  simp only [phrase_eval, Syntax.Type.Ty.share]
  unfold earlierBody
  rw [Surface.Derived.ListLaw.eval_foldValue Carrier.Base.base earlierStep_pure indexNil_pure
      (by rfl)]
  simp only [earlierStep, phrase_eval, Syntax.Core.Var.get,
    Surface.Derived.ListLaw.denoteDecode_encode, Syntax.Type.Ty.share,
    Syntax.Core.Phrase.eval_rename, Syntax.Core.JDen.comap, itemPrecedes_eval]
  simp only [indexNil_eval, indexCons_eval]
  induction coordinates with
  | nil => rfl
  | cons coordinate coordinates ih =>
      rw [List.foldr_cons, ih, Surface.Derived.ListLaw.denoteDecode_encode]
      by_cases before : coordinate.1.val < item.1.val <;> simp [before]

private theorem closedRename_apply {current : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (value : Syntax.Core.Val [] ty) (valueS : Safe value Set.univ)
    (scope : Syntax.Binding.Renaming [] current) (renamedS : Safe (value.rename scope) Set.univ)
    (input : (environment current).Carrier) :
    meaning (value.rename scope) renamedS input = meaning value valueS () :=
  rename_at value valueS scope renamedS input () (fun boundVar => nomatch boundVar)

theorem earlierItems_apply (coordinates : List (Syntax.Type.Shape.Index [n]))
    (item : Syntax.Type.Shape.Index [m]) :
    meaning (earlierItems (n := n) (m := m)) (Safe.of_pure earlierItems_pure (region := _)) ()
        (FirstOrder.List.encode (element := .index [n]) coordinates) item =
      FirstOrder.List.encode (element := .index [n])
        (coordinates.filter (fun other => decide (other.1.val < item.1.val))) := by
  have bodyS := Safe.of_pure (earlierBody_pure (n := n) (m := m)) Set.univ
  have innerS := Safe.lam bodyS
  change meaning (Syntax.Core.Phrase.lam (Syntax.Core.Phrase.lam earlierBody))
    (Safe.of_pure earlierItems_pure _) () (FirstOrder.List.encode (element := .index [n]) coordinates) item = _
  refine (congrArg (fun function :
      (Space.Types.space (.arrow (.index [m]) (.list (.index [n])))).Carrier =>
        function item)
      (lam_apply (.lam earlierBody) _ innerS ()
        (FirstOrder.List.encode (element := .index [n]) coordinates))).trans ?_
  refine (lam_apply earlierBody innerS bodyS
      (FirstOrder.List.encode (element := .index [n]) coordinates, ()) item).trans
    ?_
  refine (listFold_apply earlierStep .listNil (.var (.tail .head)) bodyS
      (Safe.of_pure earlierStep_pure _) Safe.listNil (Safe.var _) _).trans
    ?_
  simp only [var_apply, lookup_tail, lookup_head, listNil_apply, FirstOrder.List.decode_encode]
  have orderS : Safe (itemPrecedes (n := n) (m := m)) Set.univ := itemPrecedes_safe
  simp (disch := safe) only [earlierStep, lam_apply, valueSumCases_apply, sumCases_apply, ite_apply,
    inl_apply, inr_apply, unit_apply, listCons_apply, var_apply, lookup_tail, lookup_head,
    app_apply, closedRename_apply, itemPrecedes_apply]
  induction coordinates with
  | nil => rfl
  | cons coordinate coordinates ih =>
      rw [List.foldr_cons, ih]
      by_cases before : coordinate.1.val < item.1.val <;>
        simp [before, FirstOrder.List.decode_encode] <;>
        rfl

theorem earlierItems_call_apply {current : Syntax.Core.Ctx}
    {item : Syntax.Core.Val current (.index [m])} (itemS : Safe item Set.univ)
    (input : (environment current).Carrier) :
    meaning
        (.app
          (.app ((earlierItems (n := n) (m := m)).subst Syntax.Binding.Substitution.empty)
            (itemCoordinates n))
          item)
        (earlierItems_safe itemS) input =
      FirstOrder.List.encode (element := .index [n])
        (((List.finRange n).take (meaning item itemS input).1.val).map
          (fun other => (other, ()))) := by
  refine (app_apply _ _ (earlierItems_safe (n := n) itemS)
      (earlierItems_safe (n := n) itemS).app_function itemS input).trans
    ?_
  have closed := closedFunction_apply (earlierItems (n := n) (m := m))
    (Safe.of_pure earlierItems_pure (region := _)) (itemCoordinates n) (itemCoordinates_safe n)
    (earlierItems_safe (n := n) itemS).app_function input
  have called := congrArg (fun function :
      (Space.Types.space (.arrow (.index [m]) (.list (.index [n])))).Carrier =>
        function (meaning item itemS input)) closed
  rw [itemCoordinates_apply] at called
  refine called.trans (earlierItems_apply _ _) |>.trans ?_
  rw [List.filter_map]
  change FirstOrder.List.encode (element := .index [n]) (((List.finRange n).filter
    (fun other => decide (other.val < (meaning item itemS input).1.val))).map
      (fun other => (other, ()))) = _
  rw [coordinates_filter_lt]

ch def fullCount over current {n : Nat} ⊢ Fin [n + 1] := Fin.last n

theorem fullCount_safe {current : Syntax.Core.Ctx} {n : Nat} :
    Safe (fullCount (current := current) (n := n)) Set.univ := by
  unfold fullCount
  safe

theorem activeCoordinates_safe {current : Syntax.Core.Ctx}
    {active : Syntax.Core.Val current (.index [n + 1])} (activeS : Safe active Set.univ) :
    Safe
      ((Syntax.Core.Phrase.app
        (Syntax.Core.Phrase.app ((earlierItems).subst Syntax.Binding.Substitution.empty)
          (itemCoordinates n))
        active))
      Set.univ :=
  earlierItems_safe activeS

theorem activeCoordinates_pure {current : Syntax.Core.Ctx}
    {active : Syntax.Core.Val current (.index [n + 1])} (activeP : Syntax.Core.Pure active) :
    Syntax.Core.Pure ((Syntax.Core.Phrase.app
      (Syntax.Core.Phrase.app ((earlierItems).subst Syntax.Binding.Substitution.empty)
        (itemCoordinates n))
      active)) :=
  earlierItems_call_pure activeP

theorem activeCoordinates_apply {current : Syntax.Core.Ctx}
    {active : Syntax.Core.Val current (.index [n + 1])} (activeS : Safe active Set.univ)
    (input : (environment current).Carrier) :
    meaning
        ((Syntax.Core.Phrase.app
          (Syntax.Core.Phrase.app ((earlierItems).subst Syntax.Binding.Substitution.empty)
            (itemCoordinates n))
          active))
        (activeCoordinates_safe activeS) input =
      FirstOrder.List.encode (element := .index [n])
        (((List.finRange n).take (meaning active activeS input).1.val).map
          (fun item => (item, ()))) :=
  earlierItems_call_apply activeS input

theorem activeCoordinates_full_apply {current : Syntax.Core.Ctx} (n : Nat)
    (input : (environment current).Carrier) :
    meaning
        ((Syntax.Core.Phrase.app
          (Syntax.Core.Phrase.app ((earlierItems).subst Syntax.Binding.Substitution.empty)
            (itemCoordinates n))
          (fullCount (current := current) (n := n))))
        (activeCoordinates_safe (Safe.of_pure rfl (region := _))) input =
      FirstOrder.List.encode (element := .index [n])
        ((List.finRange n).map (fun item => (item, ()))) := by
  rw [activeCoordinates_apply
      (Safe.of_pure (by rfl : Syntax.Core.Pure (fullCount (current := current) (n := n)))
        (region := _))
      input]
  simp only [fullCount, literal_apply]
  change FirstOrder.List.encode (element := .index [n]) (((List.finRange n).take n).map (fun item => (item, ()))) = _
  rw [List.take_of_length_le (by simp)]

theorem slotActive_safe {current : Syntax.Core.Ctx}
    {active : Syntax.Core.Val current (.index [n + 1])} (activeS : Safe active Set.univ)
    (item : Fin n) :
    Safe
      ((Syntax.Core.Phrase.app
        (Syntax.Core.Phrase.app
          ((itemPrecedes (n := n) (m := n + 1)).subst Syntax.Binding.Substitution.empty)
          (.literal (.index [n]) (item, ())))
        active))
      Set.univ :=
  Safe.app
    (Safe.app (Safe.subst _ _ (fun boundVar => nomatch boundVar) itemPrecedes_safe)
      (Safe.literal _ _))
    activeS

theorem slotActive_apply {current : Syntax.Core.Ctx}
    {active : Syntax.Core.Val current (.index [n + 1])} (activeS : Safe active Set.univ)
    (item : Fin n) (input : (environment current).Carrier) :
    meaning
        ((Syntax.Core.Phrase.app
          (Syntax.Core.Phrase.app
            ((itemPrecedes (n := n) (m := n + 1)).subst Syntax.Binding.Substitution.empty)
            (.literal (.index [n]) (item, ())))
          active))
        (slotActive_safe activeS item) input =
      decide (item.val < (meaning active activeS input).1.val) := by
  have literal : (meaning (.literal (.index [n]) (item, ()) : Syntax.Core.Val current (.index [n]))
        (Safe.literal _ _) input).1 = item :=
    congrArg Prod.fst (literal_apply (context := current) (.index [n]) (item, ()) _ input)
  rw [itemPrecedes_call_apply (left := (.literal (.index [n]) (item, ()))) (right := active)
      (Safe.literal _ _) activeS _ input,
    literal]

def keysOf {current : Syntax.Core.Ctx} (assignment : Syntax.Core.Val current (Assignment n))
    (items : Syntax.Core.Val current (.list (.index [n]))) : Syntax.Core.Val current (.list .nat) :=
  FirstOrder.Fold.map (ch% item ⊢ assignment[item] : Syntax.Core.Val (.index [n] :: current) .nat)
    items

theorem keysOf_pure {current : Syntax.Core.Ctx}
    {assignment : Syntax.Core.Val current (Assignment n)}
    {items : Syntax.Core.Val current (.list (.index [n]))}
    (assignmentP : Syntax.Core.Pure assignment) (itemsP : Syntax.Core.Pure items) :
    Syntax.Core.Pure (keysOf assignment items) := by
  have fP : Syntax.Core.Pure (.tensorIndex (assignment.weaken (.index [n])) (.var .head)) := by
    simpa only [Syntax.Core.Pure, Syntax.Core.Phrase.admitted, Syntax.Core.Phrase.weaken,
      Syntax.Core.Phrase.admitted_rename, Syntax.Type.Ty.total, Bool.and_true] using assignmentP
  unfold keysOf FirstOrder.Fold.map
  apply Surface.Derived.List.foldValue_pure _ (Surface.Derived.List.nilValue_pure rfl) itemsP
  apply Bool.and_eq_true_iff.mpr
  refine ⟨rfl, Bool.and_eq_true_iff.mpr ⟨rfl, ?_⟩⟩
  apply Bool.and_eq_true_iff.mpr
  refine ⟨rfl, Bool.and_eq_true_iff.mpr ⟨rfl, ?_⟩⟩
  exact Surface.Derived.List.consValue_pure
    (by
      simpa only [Syntax.Core.Pure, Syntax.Core.Phrase.weaken,
        Syntax.Core.Phrase.admitted_rename] using fP)
    rfl

ch def seatAt {n : Nat} (assignment : ℕ^[n]) (item : Fin [n]) (key : ℕ) : ℕ^[n] :=
  tabulate fun (index : Fin [n]) =>
    if itemPrecedes index item then assignment[index]
    else if itemPrecedes item index then assignment[index]
    else key

theorem seatAt_call_pure {current : Syntax.Core.Ctx}
    {assignment : Syntax.Core.Val current (Assignment n)}
    {item : Syntax.Core.Val current (.index [n])} {key : Syntax.Core.Val current .nat}
    (assignmentP : Syntax.Core.Pure assignment) (itemP : Syntax.Core.Pure item)
    (keyP : Syntax.Core.Pure key) :
    Syntax.Core.Pure (.app
      (.app (.app ((seatAt (n := n)).subst Syntax.Binding.Substitution.empty) assignment) item)
      key) := by
  have closedP : Syntax.Core.Pure ((seatAt (n := n)).subst
    (Syntax.Binding.Substitution.empty : Syntax.Binding.Substitution [] current)) :=
    Syntax.Core.Phrase.admitted_subst _ (fun boundVar _ => nomatch boundVar) (by rfl)
  exact Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨closedP, assignmentP⟩, itemP⟩, keyP⟩

theorem keysOf_safe {current : Syntax.Core.Ctx}
    {assignment : Syntax.Core.Val current (Assignment n)}
    {items : Syntax.Core.Val current (.list (.index [n]))} (assignmentS : Safe assignment Set.univ)
    (itemsS : Safe items Set.univ) : Safe (keysOf assignment items) Set.univ :=
  Fold.map_safe (Safe.tensorIndex (Safe.rename _ _ assignmentS) (Safe.var _)) itemsS

theorem seatAt_safe {current : Syntax.Core.Ctx}
    {assignment : Syntax.Core.Val current (Assignment n)}
    {item : Syntax.Core.Val current (.index [n])} {key : Syntax.Core.Val current .nat}
    (assignmentS : Safe assignment Set.univ) (itemS : Safe item Set.univ)
    (keyS : Safe key Set.univ) :
    Safe
      (.app (.app (.app ((seatAt (n := n)).subst Syntax.Binding.Substitution.empty) assignment) item)
        key)
      Set.univ :=
  Safe.app
    (Safe.app
      (Safe.app
        (Safe.subst _ _ (fun boundVar => nomatch boundVar)
          (Safe.of_pure (by rfl : Syntax.Core.Pure (seatAt (n := n))) (region := _)))
        assignmentS)
      itemS)
    keyS

theorem keysOf_apply {current : Syntax.Core.Ctx}
    {assignment : Syntax.Core.Val current (Assignment n)}
    {items : Syntax.Core.Val current (.list (.index [n]))} (assignmentS : Safe assignment Set.univ)
    (itemsS : Safe items Set.univ) (safe : Safe (keysOf assignment items) Set.univ)
    (input : (environment current).Carrier) :
    meaning (keysOf assignment items) safe input =
      FirstOrder.List.encode (element := .nat)
        ((FirstOrder.List.decode (meaning items itemsS input)).map
          (fun item => meaning assignment assignmentS input item)) := by
  refine (Fold.map_apply (f := (.tensorIndex (assignment.weaken (.index [n])) (.var .head))) safe
      (Safe.tensorIndex (Safe.rename _ _ assignmentS) (Safe.var _)) itemsS input).trans
    ?_
  apply congrArg (FirstOrder.List.encode (element := .nat))
  apply List.map_congr_left
  intro item member
  rw [tensorIndex_apply (assignment.weaken (.index [n])) (.var .head) _
      (Safe.rename _ _ assignmentS) (Safe.var _),
    var_apply]
  change meaning (assignment.weaken (.index [n]) : Syntax.Core.Val (.index [n] :: current) (Assignment n))
    (Safe.rename _ _ assignmentS) (item, input) item = _
  exact congrArg (fun slots => slots item)
    (rename_at assignment assignmentS (Syntax.Binding.Renaming.weaken (.index [n]))
      (Safe.rename _ _ assignmentS) ((item, input) : (environment (.index [n] :: current)).Carrier)
      input (fun _ => rfl))

theorem seatAt_eval (pure : Syntax.Core.Pure (seatAt (n := n)))
    (assignment : Syntax.Type.Shape.Index [n] → Nat) (item : Syntax.Type.Shape.Index [n])
    (key : Nat) (index : Syntax.Type.Shape.Index [n]) :
    (seatAt (n := n)).eval Carrier.Base.base pure () assignment item key index =
      if index = item then key else assignment index := by
  simp only [seatAt, phrase_eval, Syntax.Core.Var.get]
  simp only [Syntax.Core.Phrase.eval_rename, Syntax.Core.JDen.comap, itemPrecedes_eval]
  by_cases same : index = item
  · subst same
    simp
  · have ranks : index.1.val ≠ item.1.val := fun equal =>
      same (Prod.ext (Fin.ext equal) (by cases index.2; cases item.2; rfl))
    rcases Nat.lt_or_gt_of_ne ranks with before | after
    · simp [before, same]
    · simp [after, Nat.not_lt_of_ge (Nat.le_of_lt after), same]

theorem seatAt_function_apply (assignment : (Space.Types.space (Assignment n)).Carrier)
    (item : Syntax.Type.Shape.Index [n]) (key : Nat) (index : Syntax.Type.Shape.Index [n]) :
    meaning (seatAt (n := n)) (Safe.of_pure (by rfl) (region := _)) () assignment item key index =
      if index = item then key else assignment index :=
  (closed_related (seatAt (n := n))
      (by rfl) (Safe.of_pure
        (by rfl) (region := _)) assignment (fun index => assignment index) (fun _ => rfl) item item
      rfl key key rfl index).trans
    (seatAt_eval _ (fun index => assignment index) item key index)

theorem seatAt_call_apply {current : Syntax.Core.Ctx}
    {assignment : Syntax.Core.Val current (Assignment n)}
    {item : Syntax.Core.Val current (.index [n])} {key : Syntax.Core.Val current .nat}
    (assignmentS : Safe assignment Set.univ) (itemS : Safe item Set.univ) (keyS : Safe key Set.univ)
    (callS : Safe
      (.app (.app (.app ((seatAt (n := n)).subst Syntax.Binding.Substitution.empty) assignment) item)
        key)
      Set.univ)
    (input : (environment current).Carrier) :
    meaning
        (.app
          (.app (.app ((seatAt (n := n)).subst Syntax.Binding.Substitution.empty) assignment) item)
          key)
        callS input =
      meaning (seatAt (n := n)) (Safe.of_pure
          (by rfl) (region := _)) () (meaning assignment assignmentS input)
        (meaning item itemS input) (meaning key keyS input) := by
  rw [app_apply _ _ callS callS.app_function keyS input,
    app_apply _ _ callS.app_function callS.app_function.app_function itemS input]
  have first := closedFunction_apply (seatAt (n := n)) (Safe.of_pure
      (by rfl) (region := _)) assignment assignmentS callS.app_function.app_function input
  exact congrArg
    (fun function : (Space.Types.space (.arrow (.index [n]) (.arrow .nat (Assignment n)))).Carrier =>
      function (meaning item itemS input) (meaning key keyS input))
    first

theorem seatAt_apply {current : Syntax.Core.Ctx}
    {assignment : Syntax.Core.Val current (Assignment n)}
    {item : Syntax.Core.Val current (.index [n])} {key : Syntax.Core.Val current .nat}
    (assignmentS : Safe assignment Set.univ) (itemS : Safe item Set.univ) (keyS : Safe key Set.univ)
    (safe : Safe
      (.app (.app (.app ((seatAt (n := n)).subst Syntax.Binding.Substitution.empty) assignment) item)
        key)
      Set.univ)
    (input : (environment current).Carrier) (index : Syntax.Type.Shape.Index [n]) :
    meaning
        (.app
          (.app (.app ((seatAt (n := n)).subst Syntax.Binding.Substitution.empty) assignment) item)
          key)
        safe input index =
      if index = meaning item itemS input then meaning key keyS input
      else meaning assignment assignmentS input index :=
  (congrArg (fun function : (Space.Types.space (Assignment n)).Carrier => function index)
      (seatAt_call_apply assignmentS itemS keyS safe input)).trans
    (seatAt_function_apply _ _ _ _)

theorem take_finRange_succ {n count : Nat} (below : count < n) :
    (List.finRange n).take (count + 1) = (List.finRange n).take count ++ [⟨count, below⟩] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using below), List.getElem_finRange]
  rfl

end Examples.Studies.CollapsedFilter.Support.Assignment
