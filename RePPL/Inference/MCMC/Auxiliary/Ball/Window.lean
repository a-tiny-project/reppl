module
import RePPL.Ch.Meaning.Reads.Tactic

public import RePPL.Inference.MCMC.Auxiliary.Ball
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Auxiliary.Ball.Window

open RePPL RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base
open RePPL.Ch.Syntax RePPL.Ch.Carrier.Space
open Probability.Real Probability.Measure
open RePPL.Distributions.Categorical.Runtime.Code (total Weights)
open RePPL.Inference.MCMC.Auxiliary.Pairs RePPL.Inference.MCMC.Auxiliary.Ball
open RePPL.Inference.MCMC.Auxiliary.Pick

def window {context : Ctx} (count radius : Nat) : Val (.nat :: context) (.list .nat) :=
  let candidates : Val (.nat :: context) (.list .nat) := listed (List.range count)
  let reach : Val (.nat :: context) .nat := .literal .nat radius
  ch% x ⊢ foldr (fun (y : ℕ) => fun (rest : List ℕ) =>
      if x + reach < y then rest else if y + reach < x then rest else y :: rest) [] candidates

def close (radius : Nat) (point item : Nat) : Bool :=
  !(Nat.blt (point + radius) item) && !(Nat.blt (item + radius) point)

theorem close_swap (radius : Nat) (point item : Nat) :
    close radius point item = close radius item point := by
  unfold close
  exact Bool.and_comm _ _

theorem close_self (radius point : Nat) : close radius point point = true := by
  have lower : Nat.blt (point + radius) point = false :=
    Bool.eq_false_iff.mpr fun below => by simp [Nat.blt_eq] at below; omega
  simp [close, lower]

def near (count radius : Nat) (point : Nat) : List Nat :=
  (List.range count).filter (close radius point)

theorem window_reads {context : Ctx} (count radius : Nat) :
    ∃ reading, RePPL.Ch.Meaning.Reads (window (context := context) count radius) Probability.Measure.Set.univ reading := by
  obtain ⟨candidates, candidatesReads, _⟩ :=
    listed_reads (Δ := .nat :: context) Probability.Measure.Set.univ (List.range count)
  apply Exists.intro
  unfold window
  reads

theorem window_safe {context : Ctx} (count radius : Nat) :
    Meaning.Safe (window (context := context) count radius) Probability.Measure.Set.univ :=
  safe_of_reads (window_reads count radius)

theorem window_meaning {context : Ctx} (count radius : Nat)
    (safe : Meaning.Safe (window (context := context) count radius) Probability.Measure.Set.univ) (point : Nat)
    (input : (RePPL.Ch.Meaning.Space.Types.environment context).Carrier) :
    RePPL.Ch.Meaning.FirstOrder.List.decode (RePPL.Ch.Meaning.Safe.Meaning.meaning (window count radius) safe (point, input)) =
      near count radius point := by
  obtain ⟨candidates, candidatesReads, candidatesValue⟩ :=
    listed_reads (Δ := .nat :: context) Probability.Measure.Set.univ (List.range count)
  rw [meaning_reads ?reads safe]
  case reads =>
    unfold window
    reads
  erw [RePPL.Ch.Meaning.Safe.List.foldValue_comp_apply, candidatesValue]
  rw [filter_foldr (element := .nat)
    (fun item : (RePPL.Ch.Meaning.Space.Types.space .nat).Carrier => close radius point item) _ _ ?starts ?steps]
  · rfl
  case starts => exact RePPL.Ch.Meaning.FirstOrder.List.decode_encode _
  case steps =>
    intro item rest
    read_point
    all_goals simp_all [close, Nat.blt_eq, Bool.eq_false_iff] <;> omega

def target (count : Nat) := Distributions.Categorical.Runtime.Call.call (uniform (Δ := []) count)

noncomputable def step (count radius : Nat) (nonzero : 0 < count) :
    Core.Law.LawAnswer
      (MCMC.Invariant.Law.invariantAt (Probability.QuasiBorel.Hom.identity _) .nat)
      (target count) :=
  have weightsSafe := uniform_safe (Δ := []) count
  have callSafe := Distributions.Categorical.Runtime.Call.call_safe weightsSafe
  neighbourhoodBall (Core.Law.lawDenotation (target count) callSafe)
    (window_safe count radius) (weightOf_safe weightsSafe)
    (fun _ => List.range count) (fun _ => near count radius)
    (fun _ value => (List.replicate count NNReal.one).getD value NNReal.zero)
    (fun _ => ENNReal.finite (NNReal.div NNReal.one (total (List.replicate count NNReal.one))))
    (fun _ => symmetric_filter _ List.nodup_range (close radius) (close_swap radius))
    (fun input => (categorical_law weightsSafe callSafe input
        (by rw [uniform_meaning]; exact uniform_positive count nonzero)).trans
      (by rw [uniform_meaning, List.length_replicate]))
    (fun _ value inside => List.ne_nil_of_mem (List.mem_filter.mpr ⟨inside, close_self radius value⟩))
    (fun input value _ => window_meaning count radius _ value input)
    (fun input value _ => by rw [weightOf_meaning weightsSafe, uniform_meaning])

end RePPL.Inference.MCMC.Auxiliary.Ball.Window

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
