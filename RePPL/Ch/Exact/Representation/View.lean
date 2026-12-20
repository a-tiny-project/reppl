module

public import RePPL.Meta.RuntimeOnly
public meta import RePPL.Meta.RuntimeOnly
public import RePPL.Ch.Exact.Representation.Read
public import RePPL.Ch.Exact.Representation.Law
meta import Trust.Claim
import all Init.Data.Dyadic.Basic
import all Lean.Elab.MutualInductive
meta import RePPL.Meta.CoreSpecialization

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Exact.Representation.View

open RePPL.Ch.Syntax
open Probability.Measure Probability.Discrete

namespace NNTerm

theorem _root_.RePPL.Ch.Exact.Term.NNTerm.mul_ofNNRat (left right : NNRat) :
    Term.NNTerm.mul (Term.NNTerm.ofNNRat left) (Term.NNTerm.ofNNRat right) =
      Term.NNTerm.ofNNRat (left * right) :=
  rfl

theorem _root_.RePPL.Ch.Exact.Term.NNTerm.positive?_ofNNRat {value : NNRat} (nonzero : value ≠ 0) :
    (Term.NNTerm.ofNNRat value).positive? = some true := by
  show some (decide (0 < value.val)) = some true
  rw [decide_eq_true (Rat.lt_of_le_of_ne value.nonnegative
    (fun zero => NNRat.val_ne_zero_of_ne_zero nonzero zero.symm))]

theorem _root_.RePPL.Ch.Exact.Term.NNTerm.div_ofNNRat (value : NNRat) {divisor : NNRat}
    (nonzero : divisor ≠ 0)
    (positive : Probability.Real.Construction.Dedekind.lt
      Probability.Real.Construction.Dedekind.zero (Term.NNTerm.ofNNRat divisor).val.denote) :
    Term.NNTerm.div (Term.NNTerm.ofNNRat value) ⟨(Term.NNTerm.ofNNRat divisor).val, positive⟩ =
      Term.NNTerm.ofNNRat (NNRat.inverse divisor nonzero * value) := by
  apply Subtype.ext
  show Term.rat (value.val / divisor.val) = Term.rat (divisor.val⁻¹ * value.val)
  rw [Rat.div_def, Rat.mul_comm]

end NNTerm

namespace Table

variable {α β : Type}

private theorem _root_.RePPL.Ch.Exact.Table.scale_cons (factor : NNRat) (value : α) (weight : NNRat)
    (rest : List (α × NNRat)) :
    FiniteMeasure.scale factor ⟨(value, weight) :: rest⟩ =
      ⟨(value, factor * weight) :: (FiniteMeasure.scale factor ⟨rest⟩).weights⟩ :=
  rfl

private theorem _root_.RePPL.Ch.Exact.Table.bind_cons (kernel : α → FiniteMeasure β) (value : α)
    (weight : NNRat) (rest : List (α × NNRat)) :
    FiniteMeasure.bind ⟨(value, weight) :: rest⟩ kernel =
      ⟨(FiniteMeasure.scale weight (kernel value)).weights ++
          (FiniteMeasure.bind ⟨rest⟩ kernel).weights⟩ :=
  rfl

private theorem _root_.RePPL.Ch.Exact.Table.total_cons (value : α) (weight : NNRat)
    (rest : List (α × NNRat)) :
    FiniteMeasure.total ⟨(value, weight) :: rest⟩ = weight + FiniteMeasure.total ⟨rest⟩ :=
  rfl

theorem _root_.RePPL.Ch.Exact.Table.ofFinite_scale (factor : NNRat) (measure : FiniteMeasure α) :
    Table.ofFinite (measure.scale factor) =
      (Table.ofFinite measure).scale (Term.NNTerm.ofNNRat factor) := by
  cases measure with
  | mk rows =>
      induction rows with
      | nil => rfl
      | cons row rest induction =>
          obtain ⟨value, weight⟩ := row
          rw [Table.scale_cons]
          have tail := congrArg Table.weights induction
          exact congrArg
            (fun rows => Table.mk ((value, Term.NNTerm.ofNNRat (factor * weight)) :: rows)) tail

def _root_.RePPL.Ch.Exact.Table.pruneFinite (measure : FiniteMeasure α) : FiniteMeasure α :=
  ⟨measure.weights.filter fun row => !(row.2.val == 0)⟩

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Table.pruneFinite_equivalent
    (measure : FiniteMeasure α) : Table.pruneFinite measure ≈ₘ measure := by
  intro integrand
  cases measure with
  | mk weights =>
      induction weights with
      | nil => rfl
      | cons head tail induction =>
          obtain ⟨value, weight⟩ := head
          by_cases zero : weight.val = 0
          · have dropped : Table.pruneFinite ⟨(value, weight) :: tail⟩ =
                Table.pruneFinite ⟨tail⟩ := by simp [Table.pruneFinite, zero]
            have isZero : weight = 0 := NNRat.ext (by rw [zero]; rfl)
            rw [dropped, induction]
            show _ = weight * integrand value + FiniteMeasure.integral ⟨tail⟩ integrand
            rw [isZero, NNRat.zero_mul, NNRat.zero_add]
          · have kept : Table.pruneFinite ⟨(value, weight) :: tail⟩ =
                ⟨(value, weight) :: (Table.pruneFinite ⟨tail⟩).weights⟩ := by
              simp [Table.pruneFinite, zero]
            rw [kept]
            show weight * integrand value +
                FiniteMeasure.integral (Table.pruneFinite ⟨tail⟩) integrand =
              weight * integrand value + FiniteMeasure.integral ⟨tail⟩ integrand
            rw [induction]

theorem _root_.RePPL.Ch.Exact.Table.total_ofFinite (measure : FiniteMeasure α) :
    (Table.ofFinite measure).total = Term.NNTerm.ofNNRat measure.total := by
  cases measure with
  | mk rows =>
      induction rows with
      | nil => rfl
      | cons row rest induction =>
          obtain ⟨value, weight⟩ := row
          rw [Table.total_cons]
          show Term.NNTerm.add (Term.NNTerm.ofNNRat weight) (Table.ofFinite ⟨rest⟩).total = _
          rw [induction]
          rfl

theorem _root_.RePPL.Ch.Exact.Table.divide_ofFinite (measure : FiniteMeasure α) {divisor : NNRat}
    (nonzero : divisor ≠ 0)
    (positive : Probability.Real.Construction.Dedekind.lt
      Probability.Real.Construction.Dedekind.zero (Term.NNTerm.ofNNRat divisor).val.denote) :
    (Table.ofFinite measure).divide ⟨(Term.NNTerm.ofNNRat divisor).val, positive⟩ =
      Table.ofFinite (measure.scale (NNRat.inverse divisor nonzero)) := by
  rw [Table.ofFinite_scale]
  cases measure with
  | mk rows =>
      show Table.mk ((rows.map _).map _) = Table.mk ((rows.map _).map _)
      rw [List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro entry _
      show (entry.1,
          Term.NNTerm.div (Term.NNTerm.ofNNRat entry.2)
            ⟨(Term.NNTerm.ofNNRat divisor).val, positive⟩) =
        (entry.1, Term.NNTerm.mul (Term.NNTerm.ofNNRat _) (Term.NNTerm.ofNNRat entry.2))
      rw [Term.NNTerm.div_ofNNRat entry.2 nonzero positive, Term.NNTerm.mul_ofNNRat]

end Table

noncomputable def embedMeasure {ty : Type.Ty} (evidence : FirstOrder ty)
    (measure : FiniteMeasure (ty.denote Core.base)) : Measure evidence.space :=
  (measure.map (embed evidence)).toMeasure evidence.space

@[trust_claim] theorem embedMeasure_apply {ty : Type.Ty} (evidence : FirstOrder ty)
    (measure : FiniteMeasure (ty.denote Core.base)) {region : Set (ty.denote Carrier.Base.base)}
    (measurable : evidence.space.Measurable region) :
    embedMeasure evidence measure region =
      (measure.integral fun value =>
        Read.regionWeight region (embed evidence value)).toENNReal := by
  rw [embedMeasure, ← Read.embedTable_ofFinite]
  exact Read.embedTable_ofFinite_apply evidence measure measurable

end RePPL.Ch.Exact.Representation.View
#core_private_check
