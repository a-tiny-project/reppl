module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Surface.Derived.List
public import RePPL.Ch.Syntax.List.Map

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Surface.Derived.ListLaw

open Probability

private theorem fieldDenote_eq (base : Syntax.Core.Base) (element : Syntax.Type.Ty) :
    (fun sort ctor => (Syntax.List.Declaration.fields element).fieldDenote base sort ctor.val) =
      Syntax.List.Schema.Field (element.denote base) := by
  funext sort ctor
  cases sort with
  | succ sort => rfl
  | zero =>
      cases ctor with
      | mk ctor bound =>
          cases ctor with
          | zero => rfl
          | succ ctor => cases ctor <;> rfl

private theorem castTree_eq_mapFields
    {first second : (sort : Nat) → Syntax.List.Schema.signature.Ctor sort → Type}
    (same : first = second) {sort : Nat} (tree : Tree Syntax.List.Schema.signature first sort) :
    cast (congrArg (fun family => Tree Syntax.List.Schema.signature family sort) same) tree =
      Tree.mapFields
        (fun sort ctor field => cast (congrArg (fun family => family sort ctor) same) field)
        tree := by
  cases same
  exact (Tree.mapFields_identity tree).symm

def denoteEncode (base : Syntax.Core.Base) (element : Syntax.Type.Ty) :
    List (element.denote base) → (Syntax.List.Declaration.ty element).denote base :=
  Syntax.Core.encodeList base element

def denoteDecodeAlgebra (base : Syntax.Core.Base) (element : Syntax.Type.Ty) :
    (sort : Nat) →
      Tree.Layer Syntax.List.Schema.signature
        (fun sort ctor => (Syntax.List.Declaration.fields element).fieldDenote base sort ctor.val)
        (fun _ => List (element.denote base)) sort →
      List (element.denote base)
  | 0, ⟨⟨0, _⟩, _, _⟩ => []
  | 0, ⟨⟨1, _⟩, head, tail⟩ => head :: tail ⟨0, Nat.zero_lt_succ 0⟩
  | 0, ⟨⟨_ + 2, bound⟩, _, _⟩ =>
      False.elim (by
        change _ + 2 < 2 at bound
        omega)
  | _ + 1, ⟨ctor, _, _⟩ => ctor.elim0

def denoteDecode (base : Syntax.Core.Base) (element : Syntax.Type.Ty)
    (value : (Syntax.List.Declaration.ty element).denote base) : List (element.denote base) :=
  Tree.fold (denoteDecodeAlgebra base element) value

theorem denoteEncode_nil (base : Syntax.Core.Base) (element : Syntax.Type.Ty) :
    denoteEncode base element [] =
      Tree.node (signature := Syntax.List.Schema.signature)
        (Field := fun sort ctor =>
          (Syntax.List.Declaration.fields element).fieldDenote base sort ctor.val)
        (sort := 0) ⟨0, by decide⟩ () (fun index => index.elim0) :=
  rfl

theorem denoteEncode_cons (base : Syntax.Core.Base) (element : Syntax.Type.Ty)
    (head : element.denote base) (tail : List (element.denote base)) :
    denoteEncode base element (head :: tail) =
      Tree.node (signature := Syntax.List.Schema.signature)
        (Field := fun sort ctor =>
          (Syntax.List.Declaration.fields element).fieldDenote base sort ctor.val)
        (sort := 0) ⟨1, by decide⟩ head (fun index => by
          cases index with
          | mk index bound =>
              cases index with
              | zero => exact denoteEncode base element tail
              | succ index =>
                  change index + 1 < 1 at bound
                  omega) :=
  rfl

theorem denoteEncode_eq_cast (base : Syntax.Core.Base) (element : Syntax.Type.Ty) :
    denoteEncode base element =
      fun values =>
        cast (List.Denote.denote_eq base element).symm (Syntax.List.Schema.encode values) := by
  funext values
  induction values with
  | nil =>
      change _ = cast (congrArg (fun family => Tree Syntax.List.Schema.signature family 0)
        (fieldDenote_eq base element).symm) (Tree.node ⟨0, by decide⟩ () (fun index => index.elim0))
      rw [Syntax.List.Schema.castTree_node (fieldDenote_eq base element).symm]
      apply congrArg (Tree.node (signature := Syntax.List.Schema.signature)
        (Field := fun sort ctor =>
          (Syntax.List.Declaration.fields element).fieldDenote base sort ctor.val)
        (sort := 0) ⟨0, by decide⟩ ())
      funext index
      exact index.elim0
  | cons head tail induction =>
      change _ = cast (congrArg (fun family => Tree Syntax.List.Schema.signature family 0)
        (fieldDenote_eq base element).symm) (Syntax.List.Schema.cons head (Syntax.List.Schema.encode tail))
      unfold Syntax.List.Schema.cons
      rw [Syntax.List.Schema.castTree_node (fieldDenote_eq base element).symm]
      apply congrArg (Tree.node (signature := Syntax.List.Schema.signature)
        (Field := fun sort ctor =>
          (Syntax.List.Declaration.fields element).fieldDenote base sort ctor.val)
        (sort := 0) ⟨1, by decide⟩ head)
      funext index
      cases index with
      | mk index bound =>
          cases index with
          | zero => exact induction
          | succ index =>
              change index + 1 < 1 at bound
              omega

theorem denoteDecode_eq_cast (base : Syntax.Core.Base) (element : Syntax.Type.Ty) :
    denoteDecode base element =
      fun value => Syntax.List.Schema.decode (cast (List.Denote.denote_eq base element) value) := by
  funext value
  show denoteDecode base element value =
    Syntax.List.Schema.decode (cast (List.Denote.denote_eq base element) value)
  have castTree : cast (List.Denote.denote_eq base element) value =
      Tree.mapFields
        (fun sort ctor field =>
          cast (congrArg (fun family => family sort ctor) (fieldDenote_eq base element)) field)
        value := castTree_eq_mapFields (fieldDenote_eq base element) value
  rw [castTree, ← (Syntax.List.Schema.fold_decode List.cons [] _).trans List.foldr_cons_nil,
    Syntax.List.Schema.fold, Tree.fold_mapFields, denoteDecode]
  congr 1
  funext sort layer
  cases sort with
  | succ sort => exact layer.1.elim0
  | zero =>
      rcases layer with ⟨⟨ctor, bound⟩, field, children⟩
      cases ctor with
      | zero => rfl
      | succ ctor =>
          cases ctor with
          | zero => rfl
          | succ ctor =>
              change ctor + 2 < 2 at bound
              omega

theorem denoteDecode_encode (base : Syntax.Core.Base) (element : Syntax.Type.Ty)
    (values : List (element.denote base)) :
    denoteDecode base element (denoteEncode base element values) = values := by
  rw [denoteDecode_eq_cast, denoteEncode_eq_cast]
  simp only [cast_cast, cast_eq, Syntax.List.Schema.decode_encode]

theorem denoteEncode_decode (base : Syntax.Core.Base) (element : Syntax.Type.Ty)
    (value : (Syntax.List.Declaration.ty element).denote base) :
    denoteEncode base element (denoteDecode base element value) = value := by
  rw [denoteDecode_eq_cast, denoteEncode_eq_cast]
  simp only [Syntax.List.Schema.encode_decode, cast_cast, cast_eq]

theorem eval_nilValue (base : Syntax.Core.Base) {context : Syntax.Core.Ctx}
    {element : Syntax.Type.Ty}
    (pure : Syntax.Core.Pure (List.nilValue (context := context) (element := element)))
    (environment : Syntax.Core.Env base context) :
    (List.nilValue (element := element)).eval base pure environment =
      denoteEncode base element [] := by
  rw [denoteEncode_nil]
  simp only [List.nilValue, Declared.Term.construct, Declared.Term.inject, phrase_eval]
  rfl

private theorem eval_consValue_parts (base : Syntax.Core.Base) {context : Syntax.Core.Ctx}
    {element : Syntax.Type.Ty} {head : Syntax.Core.Val context element}
    {tail : Syntax.Core.Val context (Syntax.List.Declaration.ty element)}
    (headPure : Syntax.Core.Pure head) (tailPure : Syntax.Core.Pure tail)
    (environment : Syntax.Core.Env base context) :
    (List.consValue head tail).eval base (List.consValue_pure headPure tailPure) environment =
      denoteEncode base element
        (head.eval base headPure environment ::
          denoteDecode base element (tail.eval base tailPure environment)) := by
  rw [denoteEncode_cons, denoteEncode_decode]
  simp only [List.consValue, Declared.Term.construct, Declared.Term.inject, phrase_eval]
  apply congrArg (Tree.node (signature := Syntax.List.Schema.signature)
    (Field := fun sort ctor =>
      (Syntax.List.Declaration.fields element).fieldDenote base sort ctor.val)
    (sort := 0) ⟨1, by decide⟩ (head.eval base headPure environment))
  funext index
  cases index with
  | mk index bound =>
      cases index with
      | zero => rfl
      | succ index =>
          change index + 1 < 1 at bound
          omega

private theorem close_encode (base : Syntax.Core.Base) (element : Syntax.Type.Ty)
    (values : List (element.denote base)) :
    Syntax.Type.Fields.closeLayer base
        (.data Syntax.List.Declaration.children (Syntax.List.Declaration.fields element))
        (Syntax.List.Declaration.fields element) 0
        (Tree.unroll (denoteEncode base element values)) =
      match values with
      | [] => Sum.inl ()
      | head :: tail => Sum.inr (head, denoteEncode base element tail) := by
  cases values with
  | nil => rw [denoteEncode_nil]; rfl
  | cons head tail => rw [denoteEncode_cons]; rfl

private theorem eval_viewValue_parts (base : Syntax.Core.Base) {context : Syntax.Core.Ctx}
    {element : Syntax.Type.Ty}
    {values : Syntax.Core.Val context (Syntax.List.Declaration.ty element)}
    (pure : Syntax.Core.Pure values) (environment : Syntax.Core.Env base context) :
    (List.viewValue values).eval base (List.viewValue_pure pure) environment =
      match denoteDecode base element (values.eval base pure environment) with
      | [] => Sum.inl ()
      | head :: tail => Sum.inr (head, denoteEncode base element tail) := by
  simp only [List.viewValue, phrase_eval]
  have closed :=
    close_encode base element (denoteDecode base element (values.eval base pure environment))
  rw [denoteEncode_decode] at closed
  exact closed

theorem eval_consValue (base : Syntax.Core.Base) {context : Syntax.Core.Ctx}
    {element : Syntax.Type.Ty} {head : Syntax.Core.Val context element}
    {tail : Syntax.Core.Val context (Syntax.List.Declaration.ty element)}
    (pure : Syntax.Core.Pure (List.consValue head tail))
    (environment : Syntax.Core.Env base context) :
    (List.consValue head tail).eval base pure environment =
      denoteEncode base element
        (head.eval base ((List.consValue_pure_iff head tail).mp pure).1 environment ::
          denoteDecode base element
            (tail.eval base ((List.consValue_pure_iff head tail).mp pure).2 environment)) :=
  eval_consValue_parts base ((List.consValue_pure_iff head tail).mp pure).1
    ((List.consValue_pure_iff head tail).mp pure).2 environment

theorem eval_viewValue (base : Syntax.Core.Base) {context : Syntax.Core.Ctx}
    {element : Syntax.Type.Ty}
    {values : Syntax.Core.Val context (Syntax.List.Declaration.ty element)}
    (pure : Syntax.Core.Pure (List.viewValue values)) (environment : Syntax.Core.Env base context) :
    (List.viewValue values).eval base pure environment =
      match denoteDecode base element
          (values.eval base ((List.viewValue_pure_iff values).mp pure) environment) with
      | [] => Sum.inl ()
      | head :: tail => Sum.inr (head, denoteEncode base element tail) :=
  eval_viewValue_parts base ((List.viewValue_pure_iff values).mp pure) environment

def denoteFold (base : Syntax.Core.Base) (element result : Syntax.Type.Ty)
    (step : element.denote base → result.denote base → result.denote base)
    (initial : result.denote base) (tree : (Syntax.List.Declaration.ty element).denote base) :
    result.denote base :=
  Tree.fold (Result := fun sort => ([result].getD sort .unit).denote base) (fun sort layer =>
      Syntax.Type.Fields.algebraAt base (fun sort => [result].getD sort .unit)
        (Syntax.List.Declaration.fields element) (fun sort => [result].getD sort .unit)
        (fun layer =>
          match layer with
          | .inl _ => initial
          | .inr pair => step pair.1 pair.2) sort
        (Syntax.Type.Fields.closeLayer base (fun sort => [result].getD sort .unit)
          (Syntax.List.Declaration.fields element) sort layer)) tree

theorem denoteFold_encode (base : Syntax.Core.Base) (element result : Syntax.Type.Ty)
    (step : element.denote base → result.denote base → result.denote base)
    (initial : result.denote base) (values : List (element.denote base)) :
    denoteFold base element result step initial (denoteEncode base element values) =
      values.foldr step initial := by
  induction values with
  | nil => rw [denoteEncode_nil]; rfl
  | cons head tail induction =>
      rw [denoteEncode_cons]
      change step head (denoteFold base element result step initial
        (denoteEncode base element tail)) = step head (tail.foldr step initial)
      exact congrArg (step head) induction

private theorem eval_weaken (base : Syntax.Core.Base) {context : Syntax.Core.Ctx}
    {element : Syntax.Type.Ty} (bound : Syntax.Type.Ty) (value : Syntax.Core.Val context element)
    (pure : Syntax.Core.Pure (value.weaken bound)) (head : bound.denote base)
    (environment : Syntax.Core.Env base context) :
    (value.weaken bound).eval base pure (head, environment) =
      value.eval base
        (by
          simpa only [Syntax.Core.Pure, Syntax.Core.Phrase.weaken,
            Syntax.Core.Phrase.admitted_rename] using pure)
        environment := by
  change (value.rename (Syntax.Binding.Renaming.weaken bound)).eval base pure (head, environment) = _
  rw [Syntax.Core.Phrase.eval_rename]
  simp only [Syntax.Core.JDen.comap, Syntax.Binding.Renaming.eval_weaken]

theorem eval_foldValue (base : Syntax.Core.Base) {context : Syntax.Core.Ctx}
    {element result : Syntax.Type.Ty}
    {step : Syntax.Core.Val context (.arrow element (.arrow result result))}
    {initial : Syntax.Core.Val context result}
    {values : Syntax.Core.Val context (Syntax.List.Declaration.ty element)}
    (stepPure : Syntax.Core.Pure step) (initialPure : Syntax.Core.Pure initial)
    (valuesPure : Syntax.Core.Pure values) (environment : Syntax.Core.Env base context) :
    (List.foldValue step initial values).eval base
        (List.foldValue_pure stepPure initialPure valuesPure) environment =
      (denoteDecode base element (values.eval base valuesPure environment)).foldr
        (step.eval base stepPure environment) (initial.eval base initialPure environment) := by
  simp only [List.foldValue, List.foldBody, phrase_eval]
  rw [eval_weaken, eval_weaken]
  simp only [Syntax.Type.Ty.share, Syntax.Core.Var.get]
  have folded := denoteFold_encode base element result (step.eval base stepPure environment)
    (initial.eval base initialPure environment)
    (denoteDecode base element (values.eval base valuesPure environment))
  rw [denoteEncode_decode] at folded
  refine Eq.trans ?_ folded
  unfold denoteFold
  congr 1
  funext sort layer
  congr 1
  funext argument
  cases argument <;> rfl

theorem eval_listFold (base : Syntax.Core.Base) {context : Syntax.Core.Ctx}
    {element result : Syntax.Type.Ty}
    {step : Syntax.Core.Val context (.arrow element (.arrow result result))}
    {initial : Syntax.Core.Val context result} {values : Syntax.Core.Val context (.list element)}
    (pure : Syntax.Core.Pure (Syntax.Core.Phrase.listFold step initial values))
    (environment : Syntax.Core.Env base context) :
    (Syntax.Core.Phrase.listFold step initial values).eval base pure environment =
      (denoteDecode base element
          (values.eval base ((List.foldValue_pure_iff step initial values).mp pure).2.2
            environment)).foldr
        (step.eval base ((List.foldValue_pure_iff step initial values).mp pure).1 environment)
        (initial.eval base ((List.foldValue_pure_iff step initial values).mp pure).2.1
          environment) :=
  eval_foldValue base _ _ _ environment

def mapStep {context : Syntax.Core.Ctx} {source target : Syntax.Type.Ty}
    (function : Syntax.Core.Val context (.arrow source target)) :
    Syntax.Core.Val context
      (.arrow source
        (.arrow (Syntax.List.Declaration.ty target) (Syntax.List.Declaration.ty target))) :=
  ch% fun head tail => (((function.weaken source).weaken (Syntax.List.Declaration.ty target)) : source → target) head :: tail

def mapValue {context : Syntax.Core.Ctx} {source target : Syntax.Type.Ty}
    (function : Syntax.Core.Val context (.arrow source target))
    (values : Syntax.Core.Val context (Syntax.List.Declaration.ty source)) :
    Syntax.Core.Val context (Syntax.List.Declaration.ty target) :=
  List.foldValue (mapStep function) List.nilValue values

theorem mapStep_pure {context : Syntax.Core.Ctx} {source target : Syntax.Type.Ty}
    {function : Syntax.Core.Val context (.arrow source target)} (pure : Syntax.Core.Pure function) :
    Syntax.Core.Pure (mapStep function) := by
  have total := function.admitted_total pure
  have sourceTotal : source.total = true := Syntax.Core.Pure.left total
  have targetTotal : target.total = true := Syntax.Core.Pure.right total
  have listTotal := (List.Denote.total_eq target).trans targetTotal
  have weakened : Syntax.Core.Pure
      ((function.weaken source).weaken (Syntax.List.Declaration.ty target)) := by
    simpa only [Syntax.Core.Pure, Syntax.Core.Phrase.weaken,
      Syntax.Core.Phrase.admitted_rename] using pure
  have applied : Syntax.Core.Pure (.app
    ((function.weaken source).weaken (Syntax.List.Declaration.ty target)) (.var (.tail .head))) :=
    Bool.and_eq_true_iff.mpr ⟨weakened, sourceTotal⟩
  have consPure := List.consValue_pure applied
    (show Syntax.Core.Pure (Syntax.Core.Val.var
      (context := Syntax.List.Declaration.ty target :: source :: context) .head)
      from listTotal)
  exact Bool.and_eq_true_iff.mpr ⟨sourceTotal,
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨listTotal, listTotal⟩,
      Bool.and_eq_true_iff.mpr ⟨listTotal, Bool.and_eq_true_iff.mpr ⟨listTotal, consPure⟩⟩⟩⟩

theorem mapValue_pure {context : Syntax.Core.Ctx} {source target : Syntax.Type.Ty}
    {function : Syntax.Core.Val context (.arrow source target)}
    {values : Syntax.Core.Val context (Syntax.List.Declaration.ty source)}
    (functionPure : Syntax.Core.Pure function) (valuesPure : Syntax.Core.Pure values) :
    Syntax.Core.Pure (mapValue function values) :=
  List.foldValue_pure (mapStep_pure functionPure)
    (List.nilValue_pure (Syntax.Core.Pure.right (function.admitted_total functionPure))) valuesPure

theorem eval_mapStep (base : Syntax.Core.Base) {context : Syntax.Core.Ctx}
    {source target : Syntax.Type.Ty} {function : Syntax.Core.Val context (.arrow source target)}
    (pure : Syntax.Core.Pure function) (environment : Syntax.Core.Env base context)
    (head : source.denote base) (tail : (Syntax.List.Declaration.ty target).denote base) :
    (mapStep function).eval base (mapStep_pure pure) environment head tail =
      denoteEncode base target
        (function.eval base pure environment head :: denoteDecode base target tail) := by
  simp only [mapStep, phrase_eval, Syntax.Type.Ty.share]
  have weakened : Syntax.Core.Pure
      ((function.weaken source).weaken (Syntax.List.Declaration.ty target)) := by
    simpa only [Syntax.Core.Pure, Syntax.Core.Phrase.weaken,
      Syntax.Core.Phrase.admitted_rename] using pure
  have applied : Syntax.Core.Pure (.app
    ((function.weaken source).weaken (Syntax.List.Declaration.ty target)) (.var (.tail .head))) :=
    Bool.and_eq_true_iff.mpr ⟨weakened, Syntax.Core.Pure.left (function.admitted_total pure)⟩
  have tailPure : Syntax.Core.Pure (Syntax.Core.Val.var
    (context := Syntax.List.Declaration.ty target :: source :: context) .head) :=
    (List.Denote.total_eq target).trans (Syntax.Core.Pure.right (function.admitted_total pure))
  rw [eval_consValue_parts base applied tailPure]
  simp only [phrase_eval, Syntax.Core.Var.get]
  rw [eval_weaken, eval_weaken]

theorem eval_mapValue (base : Syntax.Core.Base) {context : Syntax.Core.Ctx}
    {source target : Syntax.Type.Ty} {function : Syntax.Core.Val context (.arrow source target)}
    {values : Syntax.Core.Val context (Syntax.List.Declaration.ty source)}
    (functionPure : Syntax.Core.Pure function) (valuesPure : Syntax.Core.Pure values)
    (environment : Syntax.Core.Env base context) :
    (mapValue function values).eval base (mapValue_pure functionPure valuesPure) environment =
      denoteEncode base target
        ((denoteDecode base source (values.eval base valuesPure environment)).map
          (function.eval base functionPure environment)) := by
  change (List.foldValue (mapStep function) List.nilValue values).eval base _ environment = _
  have emptyPure := List.nilValue_pure (context := context)
    (Syntax.Core.Pure.right (function.admitted_total functionPure))
  rw [eval_foldValue base (mapStep_pure functionPure) emptyPure valuesPure]
  rw [eval_nilValue base emptyPure]
  induction denoteDecode base source (values.eval base valuesPure environment) with
  | nil => rfl
  | cons head tail induction =>
      rw [List.foldr_cons, List.map_cons, induction, eval_mapStep, denoteDecode_encode]

end RePPL.Ch.Surface.Derived.ListLaw
