module

public import RePPL.Inference.Observables.Lowering
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Observables.Lowering

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Types
open Probability Probability.Discrete RePPL.Inference.Core

variable {ι Ω : Type}

@[implicit_reducible] def context : List ι → Ctx
  | [] => []
  | _ :: is => .real .all :: context is

def argument [DecidableEq ι] (i : ι) : (is : List ι) → i ∈ is → Var (context is) (.real .all)
  | [], mem => nomatch mem
  | j :: js, mem =>
    if eq : i = j then .head else .tail (argument i js ((List.mem_cons.mp mem).resolve_left eq))

noncomputable def pack (d : ι → Rat) : (is : List ι) → (environment (context is)).Carrier
  | [] => ()
  | j :: js => (realValue (d j), pack d js)

theorem lookup_argument [DecidableEq ι] (d : ι → Rat) (i : ι) (is : List ι) (mem : i ∈ is) :
    lookup (argument i is mem) (pack d is) = realValue (d i) := by
  induction is with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons j js ih =>
    rw [argument]
    by_cases h : i = j
    · rw [dite_eq_left h, h]
      rfl
    · rw [dite_eq_right h]
      exact ih ((List.mem_cons.mp mem).resolve_left h)

def signature : List ι → Ty → Ty
  | [], ty => ty
  | _ :: is, ty => signature is (.arrow (.real .all) ty)

def close : (is : List ι) → {ty : Ty} → Val (context is) ty → Val [] (signature is ty)
  | [], _, body => body
  | _ :: is, _, body => close is (.lam body)

def applyTo (d : ι → Rat) :
    (is : List ι) → {ty : Ty} → Val [] (signature is ty) → Val [] ty
  | [], _, code => code
  | i :: is, ty, code => .app (applyTo d is (ty := .arrow (.real .all) ty) code) (literal (d i))

@[trust_claim] theorem call {ty : Ty} (d : ι → Rat) (is : List ι) (body : Val (context is) ty)
    (safe : Safe body Measure.Set.univ) :
    ∃ ok : Safe (applyTo d is (ty := ty) (close is body)) Measure.Set.univ,
      meaning (applyTo d is (ty := ty) (close is body)) ok () = meaning body safe (pack d is) := by
  induction is generalizing ty with
  | nil => exact ⟨safe, rfl⟩
  | cons i is ih =>
    have lam := Safe.lam safe
    obtain ⟨ok, eq⟩ := ih (.lam body) lam
    have arg : Reads (literal (d i)) (Γ := []) () (d i) := reads_literal _
    have step := Safe.Values.app_apply _ _ (Safe.app ok arg.safe) ok arg.safe ()
    rw [eq, arg.value, Safe.Values.lam_apply _ lam safe] at step
    exact ⟨Safe.app ok arg.safe, step⟩

variable (e : Experiment Ω ι)

def parameters := e.labels.reverse

def read [DecidableEq ι] (i : ι) : Scalar (context (parameters e)) :=
  .var (argument i (parameters e) (List.mem_reverse.mpr (e.complete i)))

theorem reads_argument [DecidableEq ι] (d : ι → Rat) (i : ι) :
    Reads (read e i) (pack d (parameters e)) (d i) :=
  ⟨Safe.var _, by unfold read; rw [Safe.Values.var_apply]; exact lookup_argument d i _ _⟩

@[implicit_reducible] def scalarFunction : Request.Interface ((ι → Rat) → Rat) :=
  ⟨Val [] (signature (parameters e) (.real .all)),
    fun code fn => ∀ d, Reads (applyTo d (parameters e) code) () (fn d)⟩

@[implicit_reducible] def ratioFunction : Request.Interface ((ι → Rat) → Option Rat) :=
  ⟨Val [] (signature (parameters e) (.sum .unit (.real .all))),
    fun code fn => ∀ d, Returns (applyTo d (parameters e) code) () (fn d)⟩

variable [DecidableEq ι] {f : Ω → Rat}

@[trust_claim] def affineProgram (a : e.Solved f) :
    Answer (Answer.identitySubject (FinitePMF Ω → Prop))
      ((Experiment.target f).identify e.data (scalarFunction e)) e.admissible :=
  a.mapCore (fun formula => close (parameters e) (affine (read e) formula)) fun _ c => by
    obtain ⟨_, ok, rfl⟩ := c.holds
    refine ⟨_, ok, ?_⟩
    intro d
    have h := reads_affine (reads_argument e d) c.exhibit
    obtain ⟨safe, same⟩ := call d (parameters e) _ h.safe
    exact ⟨safe, same.trans h.value⟩

@[trust_claim] def ratioProgram {sat : FinitePMF Ω → Option Rat → Prop}
    {domain : FinitePMF Ω → Prop}
    (a : Answer (Answer.identitySubject (FinitePMF Ω → Prop))
      ((Request.request .unread sat).identify e.data (ratioDelivery ι)) domain) :
    Answer (Answer.identitySubject (FinitePMF Ω → Prop))
      ((Request.request .unread sat).identify e.data (ratioFunction e)) domain :=
  a.mapCore (fun formula => close (parameters e) (ratio (read e) formula)) fun _ c => by
    obtain ⟨_, ok, rfl⟩ := c.holds
    refine ⟨_, ok, ?_⟩
    intro d
    have h := returns_ratio (reads_argument e d) c.exhibit
    obtain ⟨safe, same⟩ := call d (parameters e) _ h.safe
    exact ⟨safe, same.trans h.value⟩

end RePPL.Inference.Observables.Lowering
