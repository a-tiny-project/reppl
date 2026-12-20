module

public import Examples.Studies.RecursiveMemo.UrnSeating
public import RePPL.Distributions.PitmanYor.Realize
public import Probability.Measure.Exchangeable.CopyUrn.Labels
import RePPL.Ch.Syntax.EvalSimp

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.RecursiveMemo.UrnCollapse

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open RePPL.Distributions.PitmanYor
open Ch.Carrier.Space Ch.Meaning.Safe.FirstOrder Ch.Carrier.Base Ch.Syntax
open Probability.Measure Probability.Measure.Exchangeable Probability.Analysis
open Probability.Measure.Exchangeable.PitmanYor Probability.Real
open Probability.Real.Construction Probability.Real.Construction.Dedekind
open scoped Probability.Real.Grind

noncomputable section

theorem seatingPositive (α : base.Refined .positive) : (0 : selection.Carrier) < α.val := by
  have held : Dedekind.lt Dedekind.zero α.val := α.property
  rw [← Probability.Real.Grind.zero_eq]
  exact held

theorem seatingStrength_eval (ρ : Env base [.list (.real .all), .real .positive]) :
    (seatingStrength.eval base rfl ρ).val = ρ.2.1.val := by
  simp only [seatingStrength, phrase_eval, Var.get]

theorem seatingDiscount_eval (ρ : Env base [.list (.real .all), .real .positive]) :
    (seatingDiscount.eval base rfl ρ).val = (0 : selection.Carrier) := by
  simp only [seatingDiscount, phrase_eval]
  exact Dedekind.ofRat_zero.trans Probability.Real.Grind.zero_eq

theorem seatingRegime (ρ : Env base [.list (.real .all), .real .positive]) :
    InfinitePY (seatingStrength.eval base rfl ρ).val (seatingDiscount.eval base rfl ρ).val := by
  rw [seatingStrength_eval, seatingDiscount_eval]
  exact CopyUrn.zeroDiscountRegime (seatingPositive ρ.2.1)

theorem seating_kernel (ρ : Env base [.list (.real .all), .real .positive]) :
    (seatingMeaning.kernel ρ).map (Surface.Derived.ListLaw.denoteDecode base .nat)
        (FirstOrder.list_decode_measurable FirstOrder.nat) =
      ((pyUrn ρ.2.1.val 0).law
        (pySampled (CopyUrn.zeroDiscountRegime (seatingPositive ρ.2.1))) []
        (Surface.Derived.ListLaw.denoteDecode base (.real .all) ρ.1).length).map
        toList
        (toList_measurable (Space.discrete Nat)
          (Surface.Derived.ListLaw.denoteDecode base (.real .all) ρ.1).length) := by
  have result := Realize.pyPartition seatingContext (θ := seatingStrength)
    (d := seatingDiscount) rfl rfl seatingRegime (.real .all) (ys := Val.var .head) rfl
    seatingMeaning ρ
  have shape : (Val.var (Var.head : Var [.list (.real .all), .real .positive]
      (.list (.real .all)))).eval base rfl ρ = ρ.1 := by
    simp only [phrase_eval, Var.get]
  let history (θ d : selection.Carrier) (regime : InfinitePY θ d) (n : Nat) :
      Measure (Space.list (Space.discrete Nat)) :=
    ((pyUrn θ d).law (pySampled regime) (pyUrn θ d).init n).map toList
      (toList_measurable (Space.discrete Nat) n)
  change (seatingMeaning.kernel ρ).map _ _ = history
    (seatingStrength.eval base rfl ρ).val (seatingDiscount.eval base rfl ρ).val
    (seatingRegime ρ)
    (Surface.Derived.ListLaw.denoteDecode base (.real .all)
      ((Val.var .head).eval base rfl ρ)).length at result
  change (seatingMeaning.kernel ρ).map _ _ = history ρ.2.1.val 0
    (CopyUrn.zeroDiscountRegime (seatingPositive ρ.2.1))
    (Surface.Derived.ListLaw.denoteDecode base (.real .all) ρ.1).length
  simpa only [seatingStrength_eval, seatingDiscount_eval, shape] using result

end

end Examples.Studies.RecursiveMemo.UrnCollapse
