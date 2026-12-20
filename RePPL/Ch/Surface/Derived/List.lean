module

import RePPL.Ch.Surface.Core
public import RePPL.Ch.Syntax.Walk.AdmittedTotal
public import RePPL.Ch.Surface.Derived.List.Denote
public import RePPL.Ch.Syntax.Binding.Substitution
public import RePPL.Ch.Surface.Derived.Declared.Term

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Surface.Derived.List

def nilValue {context : Syntax.Core.Ctx} {element : Syntax.Type.Ty} :
    Syntax.Core.Val context (Syntax.List.Declaration.ty element) :=
  Declared.Term.construct 0 0 (by change 0 < 2; decide) (ch% ())

def consValue {context : Syntax.Core.Ctx} {element : Syntax.Type.Ty}
    (head : Syntax.Core.Val context element)
    (tail : Syntax.Core.Val context (Syntax.List.Declaration.ty element)) :
    Syntax.Core.Val context (Syntax.List.Declaration.ty element) :=
  Declared.Term.construct 0 1 (by change 1 < 2; decide) (ch% (head, tail))

def viewValue {context : Syntax.Core.Ctx} {element : Syntax.Type.Ty}
    (values : Syntax.Core.Val context (Syntax.List.Declaration.ty element)) :
    Syntax.Core.Val context (.sum .unit (.product element (Syntax.List.Declaration.ty element))) :=
  .unroll values ⟨rfl⟩

def foldBody {context : Syntax.Core.Ctx} {element result : Syntax.Type.Ty}
    (values : Syntax.Core.Val context (Syntax.List.Declaration.ty element)) :
    Syntax.Core.Val (result :: .arrow element (.arrow result result) :: context) result :=
  .fold (children := Syntax.List.Declaration.children)
    (fields := Syntax.List.Declaration.fields element) (sort := 0) (results := [result])
    (.lam (.valueSumCases (.var .head) (.var (.tail (.tail .head)))
      (.app (.app (.var (.tail (.tail (.tail .head)))) (.projectFirst (.var .head)))
        (.projectSecond (.var .head)))))
    ((values.weaken (.arrow element (.arrow result result))).weaken result) ⟨rfl⟩

def foldValue {context : Syntax.Core.Ctx} {element result : Syntax.Type.Ty}
    (step : Syntax.Core.Val context (.arrow element (.arrow result result)))
    (initial : Syntax.Core.Val context result)
    (values : Syntax.Core.Val context (Syntax.List.Declaration.ty element)) :
    Syntax.Core.Val context result :=
  ch% (fun (combine : element → result → result) (base : result) => foldBody values)
    step initial

private theorem layerTotal {element result : Syntax.Type.Ty} (elementTotal : element.total = true)
    (resultTotal : result.total = true) :
    (Syntax.Type.Ty.sum .unit (.product element result)).total = true :=
  Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr ⟨elementTotal, resultTotal⟩⟩

private theorem weakenPure {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (bound : Syntax.Type.Ty) {value : Syntax.Core.Val context ty} (pure : Syntax.Core.Pure value) :
    Syntax.Core.Pure (value.weaken bound) := by
  simpa only [Syntax.Core.Pure, Syntax.Core.Phrase.weaken,
    Syntax.Core.Phrase.admitted_rename] using pure

theorem nilValue_pure {context : Syntax.Core.Ctx} {element : Syntax.Type.Ty}
    (total : element.total = true) :
    Syntax.Core.Pure (nilValue (context := context) (element := element)) :=
  Bool.and_eq_true_iff.mpr ⟨(Denote.total_eq element).trans total,
    Bool.and_eq_true_iff.mpr ⟨rfl,
      Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨total, (Denote.total_eq element).trans total⟩, rfl⟩⟩⟩

theorem consValue_pure {context : Syntax.Core.Ctx} {element : Syntax.Type.Ty}
    {head : Syntax.Core.Val context element}
    {tail : Syntax.Core.Val context (Syntax.List.Declaration.ty element)}
    (headPure : Syntax.Core.Pure head) (tailPure : Syntax.Core.Pure tail) :
    Syntax.Core.Pure (consValue head tail) := by
  have total := head.admitted_total headPure
  exact Bool.and_eq_true_iff.mpr ⟨(Denote.total_eq element).trans total,
    Bool.and_eq_true_iff.mpr ⟨rfl,
      Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨total, (Denote.total_eq element).trans total⟩,
          Bool.and_eq_true_iff.mpr ⟨headPure, tailPure⟩⟩⟩⟩

theorem viewValue_pure {context : Syntax.Core.Ctx} {element : Syntax.Type.Ty}
    {values : Syntax.Core.Val context (Syntax.List.Declaration.ty element)}
    (pure : Syntax.Core.Pure values) : Syntax.Core.Pure (viewValue values) := by
  have total := (Denote.total_eq element).symm.trans (values.admitted_total pure)
  exact Bool.and_eq_true_iff.mpr ⟨layerTotal total ((Denote.total_eq element).trans total), pure⟩

theorem foldValue_pure {context : Syntax.Core.Ctx} {element result : Syntax.Type.Ty}
    {step : Syntax.Core.Val context (.arrow element (.arrow result result))}
    {initial : Syntax.Core.Val context result}
    {values : Syntax.Core.Val context (Syntax.List.Declaration.ty element)}
    (stepPure : Syntax.Core.Pure step) (initialPure : Syntax.Core.Pure initial)
    (valuesPure : Syntax.Core.Pure values) : Syntax.Core.Pure (foldValue step initial values) := by
  have stepTotal := step.admitted_total stepPure
  have elementTotal : element.total = true := Syntax.Core.Pure.left stepTotal
  have resultTotal : result.total = true := Syntax.Core.Pure.left (Syntax.Core.Pure.right stepTotal)
  have layer := layerTotal elementTotal resultTotal
  have pair : (Syntax.Type.Ty.product element result).total = true :=
    Bool.and_eq_true_iff.mpr ⟨elementTotal, resultTotal⟩
  have valuesWeak :=
    weakenPure result (weakenPure (.arrow element (.arrow result result)) valuesPure)
  have bodyPure : Syntax.Core.Pure (foldBody (result := result) values) := Bool.and_eq_true_iff.mpr
    ⟨resultTotal,
      Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨layer,
            Bool.and_eq_true_iff.mpr ⟨resultTotal,
              Bool.and_eq_true_iff.mpr ⟨layer,
                Bool.and_eq_true_iff.mpr ⟨resultTotal,
                  Bool.and_eq_true_iff.mpr
                    ⟨Bool.and_eq_true_iff.mpr ⟨stepTotal,
                        Bool.and_eq_true_iff.mpr
                          ⟨elementTotal, Bool.and_eq_true_iff.mpr ⟨resultTotal, pair⟩⟩⟩,
                      Bool.and_eq_true_iff.mpr
                        ⟨elementTotal, Bool.and_eq_true_iff.mpr ⟨resultTotal, pair⟩⟩⟩⟩⟩⟩⟩,
          valuesWeak⟩⟩
  exact Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨stepTotal,
            Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨resultTotal, resultTotal⟩,
              Bool.and_eq_true_iff.mpr
                ⟨resultTotal, Bool.and_eq_true_iff.mpr ⟨resultTotal, bodyPure⟩⟩⟩⟩,
          stepPure⟩,
      initialPure⟩

theorem consValue_pure_iff {context : Syntax.Core.Ctx} {element : Syntax.Type.Ty}
    (head : Syntax.Core.Val context element)
    (tail : Syntax.Core.Val context (Syntax.List.Declaration.ty element)) :
    Syntax.Core.Pure (consValue head tail) ↔ Syntax.Core.Pure head ∧ Syntax.Core.Pure tail :=
  ⟨fun pure =>
      Bool.and_eq_true_iff.mp
        (Syntax.Core.Pure.right (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure))),
    fun pure => consValue_pure pure.1 pure.2⟩

theorem viewValue_pure_iff {context : Syntax.Core.Ctx} {element : Syntax.Type.Ty}
    (values : Syntax.Core.Val context (Syntax.List.Declaration.ty element)) :
    Syntax.Core.Pure (viewValue values) ↔ Syntax.Core.Pure values :=
  ⟨Syntax.Core.Pure.right, viewValue_pure⟩

theorem foldValue_pure_iff {context : Syntax.Core.Ctx} {element result : Syntax.Type.Ty}
    (step : Syntax.Core.Val context (.arrow element (.arrow result result)))
    (initial : Syntax.Core.Val context result)
    (values : Syntax.Core.Val context (Syntax.List.Declaration.ty element)) :
    Syntax.Core.Pure (foldValue step initial values) ↔
      Syntax.Core.Pure step ∧ Syntax.Core.Pure initial ∧ Syntax.Core.Pure values := by
  constructor
  · intro pure
    refine ⟨Syntax.Core.Pure.right (Syntax.Core.Pure.left pure), Syntax.Core.Pure.right pure, ?_⟩
    have bodyPure := Syntax.Core.Pure.right (Syntax.Core.Pure.right (Syntax.Core.Pure.right
      (Syntax.Core.Pure.right (Syntax.Core.Pure.left (Syntax.Core.Pure.left pure)))))
    have valuesPure := Syntax.Core.Pure.right (Syntax.Core.Pure.right bodyPure)
    simpa only [Syntax.Core.Pure, Syntax.Core.Phrase.weaken,
      Syntax.Core.Phrase.admitted_rename] using valuesPure
  · intro pure
    exact foldValue_pure pure.1 pure.2.1 pure.2.2

end RePPL.Ch.Surface.Derived.List

namespace RePPL.Ch.Phrase

/-- Construct the empty `λCh` list (`[]`) of element type `element`. -/
abbrev _root_.RePPL.Ch.Syntax.Core.Phrase.listNil {context : Syntax.Core.Ctx}
    {element : Syntax.Type.Ty} : Syntax.Core.Val context (.list element) :=
  Surface.Derived.List.nilValue

/-- Prepend a head element to an existing `λCh` list (`head :: tail`). -/
abbrev _root_.RePPL.Ch.Syntax.Core.Phrase.listCons {context : Syntax.Core.Ctx}
    {element : Syntax.Type.Ty} (head : Syntax.Core.Val context element)
    (tail : Syntax.Core.Val context (.list element)) : Syntax.Core.Val context (.list element) :=
  Surface.Derived.List.consValue head tail

/-- Inspect the front of a `λCh` list, yielding `inl ()` when empty or
`inr (head, tail)` when non-empty. -/
abbrev _root_.RePPL.Ch.Syntax.Core.Phrase.listView {context : Syntax.Core.Ctx}
    {element : Syntax.Type.Ty} (values : Syntax.Core.Val context (.list element)) :
    Syntax.Core.Val context (.sum .unit (.product element (.list element))) :=
  Surface.Derived.List.viewValue values

/-- Fold a deterministic combining function across all elements of a `λCh` list
starting from `initial`, computing a pure summary value without random draws.

For probabilistic or scored iteration over a list, use `Code.foldM`. -/
abbrev _root_.RePPL.Ch.Syntax.Core.Phrase.listFold {context : Syntax.Core.Ctx}
    {element result : Syntax.Type.Ty}
    (step : Syntax.Core.Val context (.arrow element (.arrow result result)))
    (initial : Syntax.Core.Val context result) (values : Syntax.Core.Val context (.list element)) :
    Syntax.Core.Val context result :=
  Surface.Derived.List.foldValue step initial values

@[simp] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.listFold_admitted {context : Syntax.Core.Ctx}
    {element result : Syntax.Type.Ty}
    (step : Syntax.Core.Val context (.arrow element (.arrow result result)))
    (initial : Syntax.Core.Val context result) (values : Syntax.Core.Val context (.list element)) :
    (Syntax.Core.Phrase.listFold step initial values).admitted =
      (step.admitted && (initial.admitted && values.admitted)) :=
  Bool.eq_iff_iff.mpr ((Surface.Derived.List.foldValue_pure_iff step initial values).trans
    (by simp only [Syntax.Core.Pure, Bool.and_eq_true]))

end RePPL.Ch.Phrase

namespace RePPL.Ch.Val

/-- Construct the empty `λCh` list (`[]`) of element type `element`. -/
abbrev _root_.RePPL.Ch.Syntax.Core.Val.listNil {context : Syntax.Core.Ctx}
    {element : Syntax.Type.Ty} : Syntax.Core.Val context (.list element) :=
  Syntax.Core.Phrase.listNil

/-- Prepend a head element to an existing `λCh` list (`head :: tail`). -/
abbrev _root_.RePPL.Ch.Syntax.Core.Val.listCons {context : Syntax.Core.Ctx}
    {element : Syntax.Type.Ty} :
    Syntax.Core.Val context element →
      Syntax.Core.Val context (.list element) →
      Syntax.Core.Val context (.list element) :=
  Syntax.Core.Phrase.listCons

/-- Inspect the front of a `λCh` list, yielding `inl ()` when empty or
`inr (head, tail)` when non-empty. -/
abbrev _root_.RePPL.Ch.Syntax.Core.Val.listView {context : Syntax.Core.Ctx}
    {element : Syntax.Type.Ty} :
    Syntax.Core.Val context (.list element) →
      Syntax.Core.Val context (.sum .unit (.product element (.list element))) :=
  Syntax.Core.Phrase.listView

/-- Fold a deterministic combining function across all elements of a `λCh` list
starting from `initial`, computing a pure summary value without random draws.

For probabilistic or scored iteration over a list, use `Code.foldM`. -/
abbrev _root_.RePPL.Ch.Syntax.Core.Val.listFold {context : Syntax.Core.Ctx}
    {element result : Syntax.Type.Ty} :
    Syntax.Core.Val context (.arrow element (.arrow result result)) →
      Syntax.Core.Val context result →
      Syntax.Core.Val context (.list element) →
      Syntax.Core.Val context result :=
  Syntax.Core.Phrase.listFold

end RePPL.Ch.Val
