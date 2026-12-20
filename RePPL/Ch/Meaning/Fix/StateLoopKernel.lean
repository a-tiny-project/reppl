module

public import RePPL.Ch.Meaning.Fix.StateLoop
public import RePPL.Ch.Meaning.Safe.FirstOrder
meta import Trust.Claim

/-!
# First-order state loops

A step first order from every state makes a first-order state loop from any
safe initial state: every state is an invariant the step keeps
(`FirstOrderInterpretation.stateFix`). A kernel determines its program's
embedded law at every environment (`embed_eq_of_kernel_eq`), so two
first-order steps of one kernel make loops of one kernel
(`kernel_stateFix_congr`) by STATE-LOOP congruence.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.HigherOrder.FirstOrderInterpretation

open Probability Probability.QuasiBorel

variable {Γ : Syntax.Core.Ctx} {τ : Syntax.Type.Ty} {e : Carrier.Space.FirstOrderContext Γ}
  {o : Syntax.FirstOrder τ}

/-- KERNEL DETERMINES LAW. Two first-order programs of one kernel have one
embedded law at every environment, whatever their grades. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.embed_eq_of_kernel_eq
    {first second : Syntax.Type.Grade} {p : Syntax.Core.Code Γ first τ}
    {q : Syntax.Core.Code Γ second τ} (i : Meaning.Safe.FirstOrder.FirstOrderInterpretation e o p)
    (j : Meaning.Safe.FirstOrder.FirstOrderInterpretation e o q) (same : i.kernel = j.kernel)
    (input : (Meaning.Space.Types.environment Γ).Carrier) :
    Meaning.Space.Monad.Laws.embed first (Meaning.Space.Types.space τ)
        (Meaning.Safe.Meaning.meaning p i.safe input) =
      Meaning.Space.Monad.Laws.embed second (Meaning.Space.Types.space τ)
        (Meaning.Safe.Meaning.meaning q j.safe input) := by
  have read := congrArg
    (fun kernel : Measure.Kernel e.space o.space =>
      kernel (Meaning.FirstOrder.Values.toAtomicEnvironment e input))
    same
  simp only [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
    Meaning.FirstOrder.Values.ofAtomicEnvironment_toAtomicEnvironment] at read
  apply Meaning.FirstOrder.Values.lawMeasure_injective .sfin o
  rw [Meaning.FirstOrder.Values.lawMeasure_embed, Meaning.FirstOrder.Values.lawMeasure_embed]
  exact read

/-- A step first order from every state, beside the environment, keeps the
invariant of every state. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.stateStep_safe
    {state : Syntax.Type.Ty} {grade : Syntax.Type.Grade} {s : Syntax.FirstOrder state}
    {step : Syntax.Core.Code (state :: Γ) grade (.sum state τ)}
    (a : Meaning.Safe.FirstOrder.FirstOrderInterpretation (Carrier.Space.FirstOrderContext.cons s e)
      (Syntax.FirstOrder.sum s o) step) :
    Meaning.Safe step (Meaning.Safe.Invariant.anyState state Measure.Set.univ) :=
  Meaning.Safe.safe_restrict step (fun _ _ => trivial) a.safe

/-- A step first order from every state makes a first-order state loop from a
safe initial state. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.stateFix
    {state : Syntax.Type.Ty} {grade : Syntax.Type.Grade} (s : Syntax.FirstOrder state)
    {init : Syntax.Core.Phrase Γ (.val state)}
    {step : Syntax.Core.Code (state :: Γ) grade (.sum state τ)}
    (initSafe : Meaning.Safe init Measure.Set.univ)
    (a : Meaning.Safe.FirstOrder.FirstOrderInterpretation (Carrier.Space.FirstOrderContext.cons s e)
      (Syntax.FirstOrder.sum s o) step) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation e o (Syntax.Core.Code.stateFix init step) :=
  ⟨Meaning.Fix.StateLoop.stateFix_safe init step initSafe
      (Meaning.Safe.Invariant.anyState state Measure.Set.univ)
      Meaning.Safe.Invariant.anyState_measurable (fun _ => trivial)
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.stateStep_safe (e := e) (o := o) (s := s) a)
      (Meaning.Safe.Invariant.anyState_stays
        (Meaning.Safe.FirstOrder.FirstOrderInterpretation.stateStep_safe (e := e) (o := o) (s := s)
          a))⟩

/-- STATE-LOOP CONGRUENCE ON THE CARRIERS. Two steps first order from every
state, of one kernel, make state loops of one kernel from one initial state. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_stateFix_congr
    {state : Syntax.Type.Ty} {first second : Syntax.Type.Grade} (s : Syntax.FirstOrder state)
    {init : Syntax.Core.Phrase Γ (.val state)}
    {firstStep : Syntax.Core.Code (state :: Γ) first (.sum state τ)}
    {secondStep : Syntax.Core.Code (state :: Γ) second (.sum state τ)}
    (i : Meaning.Safe.FirstOrder.FirstOrderInterpretation e o
      (Syntax.Core.Code.stateFix init firstStep))
    (j : Meaning.Safe.FirstOrder.FirstOrderInterpretation e o
      (Syntax.Core.Code.stateFix init secondStep))
    (initSafe : Meaning.Safe init Measure.Set.univ)
    (a : Meaning.Safe.FirstOrder.FirstOrderInterpretation (Carrier.Space.FirstOrderContext.cons s e)
      (Syntax.FirstOrder.sum s o) firstStep)
    (b : Meaning.Safe.FirstOrder.FirstOrderInterpretation (Carrier.Space.FirstOrderContext.cons s e)
      (Syntax.FirstOrder.sum s o) secondStep)
    (same : a.kernel = b.kernel) : i.kernel = j.kernel := by
  have loops : Meaning.Safe.meaningOn (Syntax.Core.Code.stateFix init firstStep) _ i.safe =
      Meaning.Safe.meaningOn (Syntax.Core.Code.stateFix init secondStep) _ j.safe :=
    Meaning.Fix.StateLoop.meaningOn_stateFix_congr init firstStep secondStep i.safe j.safe initSafe
      (Meaning.Safe.Invariant.anyState state Measure.Set.univ)
      Meaning.Safe.Invariant.anyState_measurable (fun _ => trivial)
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.stateStep_safe (e := e) (o := o) (s := s) a)
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.stateStep_safe (e := e) (o := o) (s := s) b)
      (Meaning.Safe.Invariant.anyState_stays
        (Meaning.Safe.FirstOrder.FirstOrderInterpretation.stateStep_safe (e := e) (o := o) (s := s)
          a))
      fun point => by
        rw [Meaning.Safe.meaningOn_restrict firstStep (larger := Measure.Set.univ)
            (fun _ _ => trivial) a.safe point,
          Meaning.Safe.meaningOn_restrict secondStep (larger := Measure.Set.univ)
            (fun _ _ => trivial) b.safe point,
          ← Meaning.Safe.Meaning.meaning_apply firstStep a.safe point.val,
          ← Meaning.Safe.Meaning.meaning_apply secondStep b.safe point.val]
        exact Meaning.Safe.FirstOrder.FirstOrderInterpretation.embed_eq_of_kernel_eq a b same
          point.val
  apply Measure.Kernel.ext
  intro ρ
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
    Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
    Meaning.Safe.Meaning.meaning_apply, Meaning.Safe.Meaning.meaning_apply, loops]

end RePPL.Ch.HigherOrder.FirstOrderInterpretation
