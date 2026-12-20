module

public import Examples.Studies.RecursiveMemo.UrnSeating
public import RePPL.Distributions.Normal.Polar.Family.Kernel
public import RePPL.Ch.Surface.Derived.ListLaw

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.RecursiveMemo.UrnCollapse

open RePPL Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Surface.Derived.ListLaw
open Ch.Meaning Ch.Meaning.Safe.FirstOrder Ch.Carrier.Space
open RePPL.Distributions.Normal.Polar.Family.Kernel (gaussian)

abbrev PriorCtx : Ctx := [.list (.real .all), .real .positive]
abbrev MeanTy : Ty := .arrow .nat (.real .all)

abbrev meanArgument : Val (.nat :: PriorCtx) Distributions.Normal.Polar.Proposal.parameterType :=
  ch% (0, 1)

def meansDraw : Code PriorCtx .prob MeanTy := ch% mem (label : ℕ) ↦ gaussian meanArgument

def seatingDraw : Code (MeanTy :: PriorCtx) .prob (.list .nat) := seating.weaken MeanTy

def pathValue : Val (.list .nat :: MeanTy :: PriorCtx) (.list (.real .all)) :=
  ch% means, labels ⊢ labels.map means

def pathReturn : Code (.list .nat :: MeanTy :: PriorCtx) .prob (.list (.real .all)) :=
  ch% pure pathValue

def prior : Code PriorCtx .prob (.list (.real .all)) :=
  ch% do
    let means ← meansDraw
    let labels ← seatingDraw
    return labels.map means

theorem prior_eq : prior = .bind meansDraw (.bind seatingDraw pathReturn) := rfl

theorem meansDraw_safe : Safe meansDraw Probability.Measure.Set.univ := by
  unfold meansDraw
  refine Safe.mem_firstOrder .nat ?_ (.real .all)
  apply Safe.subst gaussian
  · intro ty boundVar
    cases boundVar with
    | head => exact Safe.of_pure rfl _
    | tail boundVar => exact nomatch boundVar
  · exact RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian_safe

theorem prior_safe : Safe prior Probability.Measure.Set.univ := by
  let meanContext : FirstOrderContext (MeanTy :: PriorCtx) :=
    .cons (.memo .nat (.real .all)) seatingContext
  let means : FirstOrderInterpretation seatingContext (.memo .nat (.real .all)) meansDraw :=
    ⟨meansDraw_safe⟩
  let labels : FirstOrderInterpretation meanContext (.list .nat) seatingDraw :=
    seatingMeaning.rename (Renaming.weaken MeanTy) meanContext
  let path : FirstOrderInterpretation (.cons (.list .nat) meanContext)
      (.list (.real .all)) pathReturn := FirstOrderInterpretation.ret rfl
  exact (means.bind (labels.bind path)).safe

end Examples.Studies.RecursiveMemo.UrnCollapse
