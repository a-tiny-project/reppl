module

public import RePPL.Ch.Exact.Term
public import RePPL.Ch.Carrier.Domain
public import RePPL.Ch.Syntax
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Exact.Core

open Probability.Real Probability.Real.Construction

def classify : (d : Syntax.Type.Domain) → Term → Unit ⊕ { x : Term // d.Holds x.denote }
  | .all, value => .inr ⟨value, trivial⟩
  | .nonneg, value => Term.NNTerm.classify value
  | .positive, value => Term.PosTerm.guard value
  | .nonzero, value => Term.NonzeroTerm.classify value
  | .aboveMinusOne, value => Term.AboveTerm.classify value
  | .unitInterval, value =>
      if lower : Term.le? (.rat 0) value = some true then
        if upper : Term.le? value (.rat 1) = some true then
          .inr ⟨value, by
            constructor
            · have holds := (Term.le?_sound lower).mp rfl
              simpa only [Term.denote_rat, Dedekind.ofRat_zero] using holds
            · have holds := (Term.le?_sound upper).mp rfl
              simpa only [Term.denote_rat, Dedekind.ofRat_one] using holds⟩
        else .inl ()
      else .inl ()

theorem classify_inr_val {d : Syntax.Type.Domain} {value : Term}
    {answer : { x : Term // d.Holds x.denote }} (selected : classify d value = .inr answer) :
    answer.val = value := by
  cases d with
  | all => exact (congrArg Subtype.val (Sum.inr.inj selected)).symm
  | nonneg => exact Term.NNTerm.classify_val selected
  | positive => exact Term.PosTerm.guard_val selected
  | nonzero => exact Term.NonzeroTerm.classify_val selected
  | aboveMinusOne => exact Term.AboveTerm.classify_val selected
  | unitInterval =>
      simp only [classify] at selected
      split at selected
      · split at selected
        · exact (congrArg Subtype.val (Sum.inr.inj selected)).symm
        · cases selected
      · cases selected

@[implicit_reducible] def base : Syntax.Core.Base where
  real := Term
  In := fun d x => d.Holds x.denote
  in_all := fun _ => True.intro
  mono := Syntax.Type.Domain.Holds.mono
  rat := Term.rat
  rat_mem := Syntax.Type.Domain.holdsRat_sound
  clamp := fun x => (Term.NNTerm.clamp x).val
  clamp_mem := fun x => (Term.NNTerm.clamp x).property
  classify := classify
  classify_inr := classify_inr_val
  add := Term.sum
  add_mem := fun row left right => by
    rw [Term.denote_sum]
    exact Syntax.Type.Domain.addRow_sound row left right
  mul := Term.product
  mul_mem := fun row left right => by
    rw [Term.denote_product]
    exact Syntax.Type.Domain.mulRow_sound row left right
  sub := Term.difference
  neg := Term.negation
  div := fun x y => Term.quotient x ⟨y.val, y.property⟩
  div_mem := fun row left right => by
    rw [Term.denote_quotient]
    exact Syntax.Type.Domain.divRow_sound row left right
  sqrt := fun x => Term.root ⟨x.val, x.property⟩
  sqrt_mem := fun row holds => by
    rw [Term.denote_root]
    exact Syntax.Type.Domain.sqrtRow_sound row holds
  exp := Term.exponential
  exp_mem := fun x => by
    rw [Term.denote_exponential]
    exact Probability.Analysis.exp_positive x.denote
  log := fun x => Term.logarithm ⟨x.val, x.property⟩
  lgamma := fun value => .symbol .lgamma value.val
  log1p := fun value => Term.logarithm (Term.AboveTerm.onePlus ⟨value.val, value.property⟩)
  sin := .symbol .sin
  cos := .symbol .cos
  atan := .symbol .atan
  normalCdf := fun x => (Term.UnitTerm.normalCdf x).val
  normalCdf_mem := fun x => (Term.UnitTerm.normalCdf x).property
  logNormalCdf := .symbol .logNormalCdf
  tanh := .symbol .tanh
  logistic := fun x => (Term.UnitTerm.logistic x).val
  logistic_mem := fun x => (Term.UnitTerm.logistic x).property
  pi := Term.pi
  pi_mem := Term.PosTerm.pi.property
  natFloor := fun value => value.natFloor?.getD 0
  lt := fun left right => (Term.lt? left right).getD false

instance realDecidableEq (d : Syntax.Type.Domain) :
    DecidableEq ((Syntax.Type.Ty.real d).denote base) :=
  inferInstanceAs (DecidableEq { x : Term // d.Holds x.denote })

instance baseRealDecidableEq : DecidableEq base.real := inferInstanceAs (DecidableEq Term)

end RePPL.Ch.Exact.Core

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
