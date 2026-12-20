module

public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Meaning.Safe.Rules
public import RePPL.Ch.Meaning.Safe.Arguments
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.Meaning

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Safe.Meaning
open RePPL.Ch.Meaning.Space RePPL.Ch.Meaning.Space.Types
open RePPL.Ch.Meaning.Safe.Values RePPL.Ch.Meaning.Safe.Rules
open Probability Probability.QuasiBorel

variable {ctx : Ctx}


open RePPL.Ch.Syntax.Binding

private theorem id_point (x : (environment ctx).Carrier) :
    AssignmentSafe.map (target := ctx) (arguments := Assignment.id) (region := Measure.Set.univ) AssignmentSafe.id ⟨x, trivial⟩ = x := by
  apply Substitution.environment_ext
  intro ty v
  erw [AssignmentSafe.lookup_map AssignmentSafe.id]
  exact (meaning_apply _ (Safe.var v) _).symm.trans (var_apply v (Safe.var v) x)

@[trust_claim] theorem oneArg {a b : Ty} (f : Val (a :: ctx) b) {v : Val ctx a}
    (fs : Safe f Measure.Set.univ) (vs : Safe v Measure.Set.univ)
    (ss : Safe (f.call (.cons v .id)) Measure.Set.univ) (x : (environment ctx).Carrier) :
    meaning _ ss x = meaning f fs (meaning v vs x, x) := by
  erw [call_at f fs (AssignmentSafe.cons vs AssignmentSafe.id), AssignmentSafe.map_cons vs AssignmentSafe.id, id_point,
    meaning_apply v vs x]

@[trust_claim] theorem twoArgs {a b c : Ty} (f : Val (b :: a :: ctx) c) {u : Val ctx a} {v : Val ctx b}
    (fs : Safe f Measure.Set.univ) (us : Safe u Measure.Set.univ) (vs : Safe v Measure.Set.univ)
    (ss : Safe (f.call (.cons v (.cons u .id))) Measure.Set.univ) (x : (environment ctx).Carrier) :
    meaning _ ss x = meaning f fs (meaning v vs x, meaning u us x, x) := by
  erw [call_at f fs (AssignmentSafe.cons vs (AssignmentSafe.cons us AssignmentSafe.id)),
    AssignmentSafe.map_cons vs (AssignmentSafe.cons us AssignmentSafe.id),
    AssignmentSafe.map_cons us AssignmentSafe.id, id_point, meaning_apply v vs x, meaning_apply u us x]

@[trust_claim] theorem threeArgs {a b c d : Ty} (f : Val (c :: b :: a :: ctx) d) {u : Val ctx a} {v : Val ctx b}
    {z : Val ctx c}
    (fs : Safe f Measure.Set.univ) (us : Safe u Measure.Set.univ) (vs : Safe v Measure.Set.univ)
    (zs : Safe z Measure.Set.univ)
    (ss : Safe (f.call (.cons z (.cons v (.cons u .id)))) Measure.Set.univ) (x : (environment ctx).Carrier) :
    meaning _ ss x = meaning f fs (meaning z zs x, meaning v vs x, meaning u us x, x) := by
  erw [call_at f fs (AssignmentSafe.cons zs (AssignmentSafe.cons vs (AssignmentSafe.cons us AssignmentSafe.id))),
    AssignmentSafe.map_cons zs (AssignmentSafe.cons vs (AssignmentSafe.cons us AssignmentSafe.id)),
    AssignmentSafe.map_cons vs (AssignmentSafe.cons us AssignmentSafe.id),
    AssignmentSafe.map_cons us AssignmentSafe.id, id_point, meaning_apply z zs x,
    meaning_apply v vs x, meaning_apply u us x]

@[trust_claim] theorem bindVal {a b : Ty} {body : Val (a :: ctx) b} {v : Val ctx a}
    (ss : Safe (Phrase.app (.lam body) v) Measure.Set.univ)
    (bs : Safe body Measure.Set.univ) (vs : Safe v Measure.Set.univ)
    (x : (environment ctx).Carrier) :
    meaning _ ss x = meaning body bs (meaning v vs x, x) := by
  rw [app_apply _ _ ss (Safe.lam bs) vs, lam_apply _ (Safe.lam bs) bs]

@[trust_claim] theorem fourArgs {a b c d e : Ty} (f : Val (d :: c :: b :: a :: ctx) e)
    {u : Val ctx a} {v : Val ctx b} {z : Val ctx c} {w : Val ctx d}
    (fs : Safe f Measure.Set.univ) (us : Safe u Measure.Set.univ) (vs : Safe v Measure.Set.univ)
    (zs : Safe z Measure.Set.univ) (ws : Safe w Measure.Set.univ)
    (ss : Safe (f.call (.cons w (.cons z (.cons v (.cons u .id))))) Measure.Set.univ)
    (x : (environment ctx).Carrier) :
    meaning _ ss x = meaning f fs (meaning w ws x, meaning z zs x, meaning v vs x, meaning u us x, x) := by
  have vu : AssignmentSafe (.cons v (.cons u .id)) Measure.Set.univ :=
    AssignmentSafe.cons vs (AssignmentSafe.cons us AssignmentSafe.id)
  erw [call_at f fs (AssignmentSafe.cons ws (AssignmentSafe.cons zs vu)),
    AssignmentSafe.map_cons ws (AssignmentSafe.cons zs vu), AssignmentSafe.map_cons zs vu,
    AssignmentSafe.map_cons vs (AssignmentSafe.cons us AssignmentSafe.id),
    AssignmentSafe.map_cons us AssignmentSafe.id, id_point, meaning_apply w ws x,
    meaning_apply z zs x, meaning_apply v vs x, meaning_apply u us x]

@[trust_claim] theorem fold_const {a b : Ty} (f : (space b).Carrier → (space b).Carrier)
    {body : Val (b :: a :: ctx) b} {v : Val ctx b} {xs : Val ctx (.list a)}
    (s : Safe (Val.listFold (.lam (.lam body)) v xs) Measure.Set.univ)
    (hs : Safe body Measure.Set.univ) (vs : Safe v Measure.Set.univ) (ts : Safe xs Measure.Set.univ)
    (x : (environment ctx).Carrier)
    (step : ∀ h y, meaning body hs (y, h, x) = f y) :
    meaning _ s x =
      List.foldr (fun _ y => f y) (meaning v vs x) (FirstOrder.List.decode (meaning xs ts x)) := by
  rw [listFold_apply _ _ _ s (Safe.lam (Safe.lam hs)) vs ts]
  congr 1
  funext h y
  erw [lam_apply _ _ (Safe.lam hs), lam_apply _ _ hs, step]

end RePPL.Ch.Meaning.Safe.Meaning
