module

public import RePPL.Ch.Surface.Notation
public import RePPL.Distributions.GaussianVector.NetworkLaw
public import Probability.Analysis.Gaussian.Network.Block
public import Probability.Measure.Kernel.FoldList
import RePPL.Ch.Syntax.EvalSimp
meta import RePPL.Ch.Surface.Notation

@[expose] public noncomputable section

set_option autoImplicit false

namespace Examples.Studies.RecursiveMemo.NormalRows

open Probability Probability.Measure Probability.Measure.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Gaussian
open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding Ch.Carrier.Base
open RePPL.Distributions.Functions.List
open RePPL.Ch.Surface.Derived.ListLaw
open RePPL.Distributions.GaussianVector.Network (RowTy)
open RePPL.Distributions.GaussianVector.NetworkLaw (toRow)
open RePPL.Ch.Carrier.Stock.Real (realLift)

def row (slope variance : Carrier) : Nat → Row
  | 0 => ⟨zero, [], one⟩
  | index + 1 => ⟨zero, List.replicate index zero ++ [slope], variance⟩

theorem row_shape (slope variance : Carrier) (index : Nat) :
    (row slope variance index).coefficients.length = index := by
  cases index with
  | zero => rfl
  | succ index => simp only [row, List.length_append, List.length_replicate, List.length_singleton]

theorem row_positive (slope variance : Carrier) (positive : lt zero variance) (index : Nat) :
    lt zero (row slope variance index).variance := by
  cases index with
  | zero => exact one_positive
  | succ index => exact positive

theorem row_mean_zero (slope variance : Carrier) (values : List Carrier) :
    (row slope variance 0).mean values = zero := by
  change add zero (dot [] values) = zero
  rw [dot_nil_left, add_zero]

theorem dot_last (slope : Carrier) (index : Nat) (values : List Carrier) :
    dot (List.replicate index zero ++ [slope]) values = mul slope (entry values index) := by
  induction index generalizing values with
  | zero =>
      cases values with
      | nil => exact (mul_zero slope).symm
      | cons value values => exact add_zero _
  | succ index induction =>
      cases values with
      | nil => exact (mul_zero slope).symm
      | cons value values =>
          change add (mul zero value) (dot (List.replicate index zero ++ [slope]) values) =
            mul slope (entry values index)
          rw [induction, zero_mul, zero_add]

theorem row_mean_succ (slope variance : Carrier) (index : Nat) (values : List Carrier) :
    (row slope variance (index + 1)).mean values = mul slope (entry values index) := by
  change add zero (dot (List.replicate index zero ++ [slope]) values) = _
  rw [dot_last, zero_add]

def rows (slope variance : Carrier) (count : Nat) : List Row :=
  (List.range count).map (row slope variance)

theorem rows_length (slope variance : Carrier) (count : Nat) :
    (rows slope variance count).length = count := by
  rw [rows, List.length_map, List.length_range]

theorem rows_succ (slope variance : Carrier) (count : Nat) :
    rows slope variance (count + 1) = rows slope variance count ++ [row slope variance count] := by
  rw [rows, List.range_succ, List.map_append]
  rfl

theorem rows_triangular (slope variance : Carrier) (count : Nat) :
    Triangular (rows slope variance count) := by
  intro index candidate present
  have within : index < count := by
    have bound := (List.getElem?_eq_some_iff.mp present).1
    simpa only [rows_length] using bound
  have same : candidate = row slope variance index := by
    rw [rows, List.getElem?_map, List.getElem?_range within] at present
    exact (Option.some.inj present).symm
  rw [same]
  exact row_shape slope variance index

def network (slope variance : Carrier) (positive : lt zero variance) (count : Nat) : Network where
  rows := rows slope variance count
  triangular := rows_triangular slope variance count
  positive := by
    intro candidate member
    obtain ⟨index, _, rfl⟩ := List.mem_map.mp member
    exact row_positive slope variance positive index

theorem restKernel_rows (slope variance : Carrier) (count : Nat) :
    restKernel (rows slope variance count) =
      Kernel.foldList (fun index => (row slope variance index).appendKernel) (List.range count) := by
  have mapped : ∀ indices : List Nat,
      restKernel (indices.map (row slope variance)) =
        Kernel.foldList (fun index => (row slope variance index).appendKernel) indices := by
    intro indices
    induction indices with
    | nil => rfl
    | cons index indices induction =>
        simp only [List.map_cons, restKernel, Kernel.foldList_cons, induction]
  exact mapped (List.range count)

abbrev Parameter : Ty := .product (.real .all) (.real .positive)

def typedRow (parameters : Parameter.denote base) : Nat → RowTy.denote base
  | 0 => (realLift zero, (realList [], ⟨one, one_positive⟩))
  | index + 1 => (realLift zero, (realList (List.replicate index (zero : Carrier) ++ [(show Carrier from parameters.1.val)]), parameters.2))

theorem typedRow_read (parameters : Parameter.denote base) (index : Nat) :
    toRow (typedRow parameters index) = row parameters.1.val parameters.2.val index := by
  cases index with
  | zero => unfold toRow typedRow row; rw [reals_realList]; rfl
  | succ index => unfold toRow typedRow row; rw [reals_realList]; rfl

def typedRows (parameters : Parameter.denote base) (count : Nat) : List (RowTy.denote base) :=
  (List.range count).map (typedRow parameters)

theorem typedRows_read (parameters : Parameter.denote base) (count : Nat) :
    (typedRows parameters count).map toRow = rows parameters.1.val parameters.2.val count := by
  rw [typedRows, rows, List.map_map]
  exact List.map_congr_left fun index _ => typedRow_read parameters index

ch def tailRowsFn over c {α : Ty} ⊢ (ℝ × ℝ>0) → List ℝ → List α → List RowTy :=
  fun parameters zeros shape =>
    (foldr
      (fun ignored rest before =>
        (0, (snocFn before parameters.1, parameters.2)) :: rest (0 :: before))
      (fun before => []) shape : List ℝ → List RowTy) zeros

ch def rowsFn over c {α : Ty} ⊢ (ℝ × ℝ>0) → List α → List RowTy :=
  fun parameters shape =>
    match listView shape with
    | inl empty => []
    | inr pair => (0, ([], 1)) :: tailRowsFn parameters [] pair.2

variable {c : Ctx} {α : Ty}

private theorem snocFn_encoded_eval (env : Env base c) (pure : Pure (snocFn (c := c)))
    (values : (Ty.list (.real .all)).denote base) (last : (Ty.real .all).denote base) :
    (snocFn (c := c)).eval base pure env values last =
      realList (reals values ++ [(show Carrier from last.val)]) := by
  calc
    _ = (snocFn (c := c)).eval base pure env (realList (reals values)) last :=
      congrArg (fun input => (snocFn (c := c)).eval base pure env input last)
        (realList_reals values).symm
    _ = _ := snocFn_eval env pure (reals values) last.val

theorem tailRowsFn_eval (env : Env base c)
    (pure : Pure (tailRowsFn (c := c) (α := α)))
    (parameters : Parameter.denote base) (start : Nat) (shape : List (α.denote base)) :
    (tailRowsFn (c := c) (α := α)).eval base pure env parameters
        (realList (List.replicate start zero)) (denoteEncode base α shape) =
      denoteEncode base RowTy ((List.range' (start + 1) shape.length).map (typedRow parameters)) := by
  revert pure
  unfold tailRowsFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.left (Pure.right (Pure.right (Pure.right pure))))
  simp only [phrase_eval, Ty.share]
  rw [eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, denoteDecode_encode,
    eval_consValue, eval_nilValue]
  have literalZero : LiteralForm.denote base (place := .top) (.real .all) (⟨0, rfl⟩ : Domain.RatIn .all) = realLift zero := by
    apply Subtype.ext
    exact rat_zero
  simp only [literalZero, snocFn_encoded_eval]
  induction shape generalizing start with
  | nil => rfl
  | cons value shape induction =>
      simp only [List.foldr_cons, reals_realList, decode_realList, List.map_replicate,
        List.length_cons, List.range'_succ, List.map_cons]
      rw [show denoteEncode base (.real .all) (realLift zero :: List.replicate start (realLift zero)) =
        realList (List.replicate (start + 1) zero) from by
          simp only [realList, List.replicate_succ, List.map_cons, List.map_replicate]]
      rw [induction, denoteDecode_encode]
      rfl

theorem rowsFn_eval (env : Env base c)
    (pure : Pure (rowsFn (c := c) (α := α)))
    (parameters : Parameter.denote base) (shape : List (α.denote base)) :
    (rowsFn (c := c) (α := α)).eval base pure env parameters (denoteEncode base α shape) =
      denoteEncode base RowTy (typedRows parameters shape.length) := by
  revert pure
  unfold rowsFn
  intro pure
  simp only [phrase_eval, Ty.share, Var.get, eval_viewValue, denoteDecode_encode]
  cases shape with
  | nil => simp only [eval_nilValue]; rfl
  | cons value shape =>
      simp only [phrase_eval, Var.get, eval_consValue, eval_nilValue]
      rw [show denoteEncode base (.real .all) [] = realList (List.replicate 0 zero) from rfl]
      rw [tailRowsFn_eval, denoteDecode_encode]
      simp only [typedRows, List.length_cons, List.range_eq_range', List.range'_succ,
        List.map_cons]
      congr 2
      apply Prod.ext
      · apply Subtype.ext
        exact rat_zero
      · apply Prod.ext
        · rfl
        · apply Subtype.ext
          exact ofRat_one

theorem rowsFn_read (env : Env base c)
    (pure : Pure (rowsFn (c := c) (α := α)))
    (parameters : Parameter.denote base) (shape : List (α.denote base)) :
    (denoteDecode base RowTy
      ((rowsFn (c := c) (α := α)).eval base pure env parameters (denoteEncode base α shape))).map toRow =
        rows parameters.1.val parameters.2.val shape.length := by
  rw [rowsFn_eval, denoteDecode_encode, typedRows_read]

end Examples.Studies.RecursiveMemo.NormalRows
