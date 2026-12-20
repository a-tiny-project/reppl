module

public import Examples.Studies.OpenRelations.Path
public import Examples.Studies.OpenRelations.Model
import RePPL.Ch.Syntax.EvalSimp
import RePPL.Ch.Meaning.Measurable.Substitution
meta import Trust.Claim

@[expose] public noncomputable section

set_option autoImplicit false

namespace Examples.Studies.OpenRelations

open RePPL.Ch RePPL.Ch.Carrier.Base RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Surface.Derived.ListLaw
open RePPL.Ch.Meaning.Measurable.Substitution RePPL.Ch.Syntax.Binding

private theorem evalCall {Γ Δ : Ctx} {t : Ty} {v : Val Γ t} (pv : Pure v) (a : Assignment Δ Γ)
    (pure : Pure (v.call a)) (env : Env base Δ) :
    (v.call a).eval base pure env = v.eval base pv (Substitution.evalV base a.substitution env) := by
  rw [Phrase.eval_eq_evalV, evalV_call, Phrase.eval_eq_evalV]
  rfl

private theorem evalEmpty {Γ : Ctx} (env : Env base Γ) :
    Substitution.evalV base (@Substitution.empty Γ) env = () := rfl

private theorem evalNil {Γ : Ctx} {t : Ty} (p : Pure (@Val.listNil Γ t)) (env : Env base Γ) :
    (Val.listNil (element := t)).eval base p env = denoteEncode base t [] :=
  eval_nilValue base p env

abbrev Edge.denote (e : Edge) : Model.Edge.denote base := (e.src, e.rel, e.dst)

abbrev Step.denote (h : Step) : Model.Hop.denote base := (h.rel, h.backward)

abbrev graph (g : Graph) := denoteEncode base Model.Edge (g.map Edge.denote)

abbrev program (hs : Program) := denoteEncode base Model.Hop (hs.map Step.denote)

abbrev nodes (xs : List Nat) := denoteEncode base .nat xs

theorem member_eval (x : Nat) (xs : List Nat) :
    Model.member.eval base rfl (nodes xs, x, ()) = xs.contains x := by
  unfold Model.member
  rw [eval_foldValue base rfl rfl rfl]
  simp only [nodes, phrase_eval, Var.get, BinaryOp.eval, denoteDecode_encode]
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [List.foldr_cons, List.contains_cons, ih]
    simp only [Ty.share, LiteralForm.denote]
    change _ = (x.beq y || ys.contains x)
    cases x.beq y <;> rfl

theorem predecessors_eval (g : Graph) (h : Step) (ys : List Nat) :
    Model.predecessors.eval base rfl (nodes ys, h.denote, graph g, ()) =
      nodes (predecessors g h ys) := by
  unfold Model.predecessors
  rw [eval_foldValue base rfl rfl rfl]
  erw [evalNil (t := .nat) (Γ := [.list .nat, Model.Hop, Model.Graph]) rfl]
  simp only [graph, phrase_eval, Var.get, BinaryOp.eval, Ty.share, denoteDecode_encode,
    Val.listCons, Phrase.listCons, eval_consValue,
    evalCall (v := Model.member) rfl, evalV_cons, evalV_base, evalEmpty, member_eval]
  induction g with
  | nil => rfl
  | cons e g ih =>
    rw [List.map_cons, List.foldr_cons, ih]
    have rel : e.rel.beq h.rel = (e.rel == h.rel) := rfl
    simp only [LiteralForm.denote, nodes, denoteDecode_encode, predecessors,
      List.foldr_cons, Step.fromNode, Step.toNode, rel]
    rcases h with ⟨r, _ | _⟩ <;>
      cases (e.rel == r) <;> simp
    · by_cases hy : e.dst ∈ ys <;> simp [hy]
    · by_cases hy : e.src ∈ ys <;> simp [hy]

@[trust_claim] theorem holds_iff (g : Graph) (path : Program) (x y : Nat) :
    Model.holds.eval base rfl (y, x, program path, graph g, ()) = true ↔
      (reachable g path x).testBit y = true := by
  rw [reachable_iff]
  unfold Model.holds
  erw [evalCall (v := Model.member) rfl]
  simp only [evalV_cons, evalV_base, evalEmpty]
  erw [← Phrase.eval_eq_evalV base _ rfl, eval_foldValue (element := Model.Hop) base rfl rfl rfl]
  simp only [program, phrase_eval, Var.get, Ty.share, denoteDecode_encode,
    evalCall (v := Model.predecessors) rfl, evalV_cons, evalV_base, evalEmpty]
  erw [eval_consValue (element := .nat) base rfl,
    evalNil (t := .nat) (Γ := [.nat, .nat, Model.Path, Model.Graph]) rfl]
  simp only [phrase_eval, Var.get, denoteDecode_encode]
  have backward :
      (path.map Step.denote).foldr (fun h zs =>
        Model.predecessors.eval base rfl (zs, h, graph g, ())) (nodes [y]) =
      nodes (path.foldr (predecessors g) [y]) := by
    induction path with
    | nil => rfl
    | cons h path ih =>
      rw [List.map_cons, List.foldr_cons, List.foldr_cons, ih, predecessors_eval]
  erw [backward, member_eval]
  exact List.contains_iff_mem

end Examples.Studies.OpenRelations
