module
import RePPL.Ch.Meaning.Safe.TacticAttr

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import Probability.Measure.Exchangeable.PitmanYor
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Meaning.Safe.Equations
meta import RePPL.Ch.Meaning.Safe.Tactic

@[expose] public section

/-! Church values for a list's labels in first-use order. `withoutLabel`
filters one label from a list, and `labels` lists every label once in the
order it first occurs. Their laws hold in every surrounding context. -/

set_option autoImplicit false

namespace RePPL.Distributions.PitmanYor.Labels

open RePPL.Ch RePPL.Ch.Syntax.Core
open Probability.Measure (Set)
open Probability.Measure.Exchangeable.PitmanYor

variable {context : Ctx}

/-- A list of labels without the label bound beneath it. -/
def withoutLabel : Val (.list .nat :: .nat :: context) (.list .nat) :=
  ch% label, values ⊢
    foldr (fun (other : ℕ) => fun (kept : List ℕ) =>
      if other == label then kept else other :: kept) [] values

/-- The seating's distinct labels, in the order they were first used. -/
def labels : Val (.list .nat :: context) (.list .nat) :=
  ch% values ⊢
    foldr (fun (label : ℕ) => fun (kept : List ℕ) => label :: withoutLabel) [] values

/-- The step that drops one label reads it against the label beneath it. -/
private theorem withoutLabelStep_apply
    (safe : Meaning.Safe (withoutLabel (context := context)) Set.univ)
    (input : (Meaning.Space.Types.environment (.list .nat :: .nat :: context)).Carrier)
    (other : Nat) (kept : (Meaning.Space.Types.space (.list .nat)).Carrier) :
    Meaning.Safe.Meaning.meaning _ safe.listFold_step input other kept =
      cond (Nat.beq other input.2.1) kept
        (Meaning.FirstOrder.List.encode (element := .nat)
          (other :: Meaning.FirstOrder.List.decode (element := .nat) kept)) := by
  refine (congrArg (fun map => map.toFun kept)
      (Meaning.Safe.Values.lam_apply _ safe.listFold_step
        (by exact Meaning.Safe.of_pure rfl _) input other)).trans
    ?_
  refine (Meaning.Safe.Values.lam_apply (argument := .list .nat) _ _
      (by exact Meaning.Safe.of_pure rfl _) _ kept).trans
    ?_
  refine (Meaning.Safe.Values.ite_apply _ _ _ _
      (by exact Meaning.Safe.of_pure rfl _)
      (by exact Meaning.Safe.of_pure rfl _) (by exact Meaning.Safe.of_pure rfl _) _).trans
    ?_
  simp (disch := safe) only [meaning_simps]
  rfl

theorem withoutLabel_apply (safe : Meaning.Safe (withoutLabel (context := context)) Set.univ)
    (rest : List Nat) (label : Nat) (input : (Meaning.Space.Types.environment context).Carrier) :
    Meaning.Safe.Meaning.meaning withoutLabel safe
        (Meaning.FirstOrder.List.encode (element := .nat) rest, (label, input)) =
      Meaning.FirstOrder.List.encode (element := .nat)
        (rest.filter (fun (other : Nat) => decide (other ≠ label))) := by
  refine (Meaning.Safe.Values.listFold_apply _ _ _ safe safe.listFold_step Meaning.Safe.listNil
      (Meaning.Safe.var _)
      (Meaning.FirstOrder.List.encode (element := .nat) rest, (label, input))).trans
    ?_
  simp only [Meaning.Safe.Rules.listNil_apply, Meaning.Safe.Values.var_apply,
    Meaning.Safe.Tactic.lookup_head, Meaning.FirstOrder.List.decode_encode]
  refine (congrArg
      (fun step => List.foldr step (Meaning.FirstOrder.List.encode (element := .nat) []) rest)
      (funext fun other =>
        funext fun kept =>
          withoutLabelStep_apply safe
            (Meaning.FirstOrder.List.encode (element := .nat) rest, (label, input)) other
            kept)).trans
    ?_
  clear safe
  induction rest with
  | nil => rfl
  | cons other rest induction =>
      show cond (Nat.beq other label)
          (List.foldr _ (Meaning.FirstOrder.List.encode (element := .nat) []) rest)
          (Meaning.FirstOrder.List.encode (element := .nat)
            (other ::
              Meaning.FirstOrder.List.decode
                (List.foldr _ (Meaning.FirstOrder.List.encode (element := .nat) []) rest))) = _
      rw [induction, Meaning.FirstOrder.List.decode_encode]
      cases same : Nat.beq other label
      · exact congrArg (Meaning.FirstOrder.List.encode (element := .nat))
          (List.filter_cons_of_pos (by simpa using Nat.ne_of_beq_eq_false same)).symm
      · exact congrArg (Meaning.FirstOrder.List.encode (element := .nat))
          (List.filter_cons_of_neg (by simpa using Nat.eq_of_beq_eq_true same)).symm

theorem labels_apply (safe : Meaning.Safe (labels (context := context)) Set.univ)
    (seating : List Nat) (input : (Meaning.Space.Types.environment context).Carrier) :
    Meaning.Safe.Meaning.meaning labels safe
        (Meaning.FirstOrder.List.encode (element := .nat) seating, input) =
      Meaning.FirstOrder.List.encode (element := .nat) (firstUse seating) := by
  refine (Meaning.Safe.Values.listFold_apply _ _ _ safe safe.listFold_step Meaning.Safe.listNil
      (Meaning.Safe.var _) (Meaning.FirstOrder.List.encode (element := .nat) seating, input)).trans
    ?_
  simp only [Meaning.Safe.Rules.listNil_apply, Meaning.Safe.Values.var_apply,
    Meaning.Safe.Tactic.lookup_head, Meaning.FirstOrder.List.decode_encode]
  generalize Meaning.FirstOrder.List.encode (element := .nat) seating = values
  induction seating with
  | nil => rfl
  | cons label seating induction =>
      show Meaning.Safe.Meaning.meaning _ safe.listFold_step (values, input) label
          (List.foldr _ _ seating) = _
      rw [induction]
      refine (congrArg
          (fun map =>
            map.toFun (Meaning.FirstOrder.List.encode (element := .nat) (firstUse seating)))
          (Meaning.Safe.Values.lam_apply _ safe.listFold_step
            (by exact Meaning.Safe.of_pure rfl _) (values, input) label)).trans
        ?_
      refine (Meaning.Safe.Values.lam_apply (argument := .list .nat) _ _
          (by exact Meaning.Safe.of_pure rfl _) _ _).trans
        ?_
      refine (Meaning.Safe.Rules.listCons_apply _ _ _ (Meaning.Safe.var _)
          (Meaning.Safe.of_pure rfl _) _).trans
        ?_
      simp only [Meaning.Safe.Values.var_apply, Meaning.Safe.Tactic.lookup_tail,
        Meaning.Safe.Tactic.lookup_head]
      refine (congrArg
          (fun rest =>
            Meaning.FirstOrder.List.encode (element := .nat)
              (label :: Meaning.FirstOrder.List.decode (element := .nat) rest))
          (withoutLabel_apply (context := .list .nat :: context) (Meaning.Safe.of_pure rfl _)
            (firstUse seating) label (values, input))).trans
        ?_
      exact congrArg (Meaning.FirstOrder.List.encode (element := .nat))
        (congrArg (List.cons label) (Meaning.FirstOrder.List.decode_encode _))

end RePPL.Distributions.PitmanYor.Labels
