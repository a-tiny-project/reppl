module

public import RePPL.Ch.Meaning.Safe.Arguments
public import RePPL.Ch.Meaning.Safe.Values

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.ClosedCall

open Probability Syntax.Core Syntax.Type Syntax.Binding Space.Types Safe.Meaning

variable {context : Ctx} {a b c t : Ty} {x : Val context a} {y : Val context b} {z : Val context c}

def one (body : Val [a] t) (x : Val context a) : Val context t :=
  body.call (.cons x .nil)

theorem one_safe {body : Val [a] t} (h : Safe body Measure.Set.univ) (hx : Safe x Measure.Set.univ) :
    Safe (one body x) Measure.Set.univ :=
  subst body (Assignment.cons x .nil).substitution (AssignmentSafe.cons hx AssignmentSafe.nil) h

theorem one_apply {body : Val [a] t} (h : Safe body Measure.Set.univ) (hx : Safe x Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (one body x) (one_safe h hx) input = meaning body h (meaning x hx input, ()) := by
  apply subst_at body h (Assignment.cons x .nil).substitution (AssignmentSafe.cons hx AssignmentSafe.nil)
  intro ty bound
  match bound with
  | .head => rfl

def two (body : Val [a, b] t) (x : Val context a) (y : Val context b) : Val context t :=
  body.call (.cons x (.cons y .nil))

theorem two_safe {body : Val [a, b] t} (h : Safe body Measure.Set.univ)
    (hx : Safe x Measure.Set.univ) (hy : Safe y Measure.Set.univ) :
    Safe (two body x y) Measure.Set.univ :=
  subst body (Assignment.cons x (.cons y .nil)).substitution
    (AssignmentSafe.cons hx (AssignmentSafe.cons hy AssignmentSafe.nil)) h

theorem two_apply {body : Val [a, b] t} (h : Safe body Measure.Set.univ)
    (hx : Safe x Measure.Set.univ) (hy : Safe y Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (two body x y) (two_safe h hx hy) input = meaning body h (meaning x hx input, meaning y hy input, ()) := by
  apply subst_at body h (Assignment.cons x (.cons y .nil)).substitution
    (AssignmentSafe.cons hx (AssignmentSafe.cons hy AssignmentSafe.nil))
  intro ty bound
  match bound with
  | .head => rfl
  | .tail .head => rfl

def three (body : Val [a, b, c] t) (x : Val context a) (y : Val context b) (z : Val context c) : Val context t :=
  body.call (.cons x (.cons y (.cons z .nil)))

theorem three_safe {body : Val [a, b, c] t} (h : Safe body Measure.Set.univ)
    (hx : Safe x Measure.Set.univ) (hy : Safe y Measure.Set.univ) (hz : Safe z Measure.Set.univ) :
    Safe (three body x y z) Measure.Set.univ :=
  subst body (Assignment.cons x (.cons y (.cons z .nil))).substitution
    (AssignmentSafe.cons hx (AssignmentSafe.cons hy (AssignmentSafe.cons hz AssignmentSafe.nil))) h

theorem three_apply {body : Val [a, b, c] t} (h : Safe body Measure.Set.univ)
    (hx : Safe x Measure.Set.univ) (hy : Safe y Measure.Set.univ) (hz : Safe z Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (three body x y z) (three_safe h hx hy hz) input =
      meaning body h (meaning x hx input, meaning y hy input, meaning z hz input, ()) := by
  apply subst_at body h (Assignment.cons x (.cons y (.cons z .nil))).substitution
    (AssignmentSafe.cons hx (AssignmentSafe.cons hy (AssignmentSafe.cons hz AssignmentSafe.nil)))
  intro ty bound
  match bound with
  | .head => rfl
  | .tail .head => rfl
  | .tail (.tail .head) => rfl

end RePPL.Ch.Meaning.Safe.ClosedCall
