module

public import Probability.Domain.Order

namespace Probability.Domain

public section

universe u v w

structure Pointed {α : Type u} (D : CPO α) where
  bottom : α
  below : ∀ x, D.le bottom x

namespace Pointed

variable {α : Type u} {D : CPO α}

@[expose] def iterate (P : Pointed D) (f : α → α) : Nat → α
  | 0 => P.bottom
  | n + 1 => f (P.iterate f n)

theorem iterate_step (P : Pointed D) {f : α → α}
    (hm : ∀ {x y}, D.le x y → D.le (f x) (f y)) (n : Nat) :
    D.le (P.iterate f n) (P.iterate f (n + 1)) := by
  induction n with
  | zero => exact P.below _
  | succ n ih => exact hm ih

theorem iterate_chain (P : Pointed D) {f : α → α}
    (hm : ∀ {x y}, D.le x y → D.le (f x) (f y)) : D.Chain (P.iterate f) := by
  intro i j h
  induction h with
  | refl => exact D.refl _
  | @step j h ih => exact D.trans ih (P.iterate_step hm j)

@[expose] def fix (P : Pointed D) (f : α → α) (hf : D.Continuous D f) : α :=
  D.sup (P.iterate f) (P.iterate_chain hf.monotone)

theorem fix_unfold (P : Pointed D) {f : α → α} (hf : D.Continuous D f) :
    f (P.fix f hf) = P.fix f hf := by
  unfold fix
  rw [hf.preserves]
  apply D.antisymm
  · apply D.sup_least
    intro n
    exact D.below_sup (P.iterate f) _ (n + 1)
  · apply D.sup_least
    intro n
    cases n with
    | zero => exact P.below _
    | succ n => exact D.below_sup (fun n => f (P.iterate f n)) _ n

theorem fix_least_prefixed (P : Pointed D) {f : α → α} (hf : D.Continuous D f)
    (x : α) (hx : D.le (f x) x) : D.le (P.fix f hf) x := by
  apply D.sup_least
  intro n
  induction n with
  | zero => exact P.below x
  | succ n ih => exact D.trans (hf.monotone ih) hx

theorem fix_least (P : Pointed D) {f : α → α} (hf : D.Continuous D f)
    (x : α) (hx : f x = x) : D.le (P.fix f hf) x :=
  P.fix_least_prefixed hf x (by rw [hx]; exact D.refl x)

end Pointed

namespace CPO

variable {α : Type u}

@[expose] def Admissible (D : CPO α) (predicate : α → Prop) : Prop :=
  ∀ c hc, (∀ n, predicate (c n)) → predicate (D.sup c hc)

theorem admissible_le (D : CPO α) (x : α) : D.Admissible (fun y => D.le y x) :=
  fun _ _ h => D.sup_least _ _ x h

end CPO

theorem Pointed.fix_induction {α : Type u} {D : CPO α} (P : Pointed D)
    {f : α → α} (hf : D.Continuous D f) {predicate : α → Prop}
    (admissible : D.Admissible predicate) (base : predicate P.bottom)
    (step : ∀ x, predicate x → predicate (f x)) : predicate (P.fix f hf) := by
  apply admissible
  intro n
  induction n with
  | zero => exact base
  | succ n ih => exact step _ ih

/-- A stage-indexed relation holds between corresponding iterates when it
holds at bottom and each related pair of iterates remains related after a step. -/
theorem Pointed.iterate_coherent {α : Type u} {β : Type v} {D : CPO α} {E : CPO β}
    (P : Pointed D) (Q : Pointed E) {f : α → α} {g : β → β}
    {R : Nat → α → β → Prop} (base : R 0 P.bottom Q.bottom)
    (step : ∀ n, R n (P.iterate f n) (Q.iterate g n) →
      R (n + 1) (f (P.iterate f n)) (g (Q.iterate g n))) (n : Nat) :
    R n (P.iterate f n) (Q.iterate g n) := by
  induction n with
  | zero => exact base
  | succ n previous => exact step n previous

/-- Continuous observations of two least fixed points agree when they agree
at bottom and each agreeing pair of iterates still agrees after a step. -/
theorem Pointed.fix_coherent
    {α : Type u} {β : Type v} {γ : Type w}
    {D : CPO α} {E : CPO β} {F : CPO γ}
    (P : Pointed D) (Q : Pointed E)
    {f : α → α} {g : β → β} {h : α → γ} {k : β → γ}
    (hf : D.Continuous D f) (hg : E.Continuous E g)
    (hh : D.Continuous F h) (hk : E.Continuous F k)
    (base : h P.bottom = k Q.bottom)
    (step : ∀ n, h (P.iterate f n) = k (Q.iterate g n) →
      h (f (P.iterate f n)) = k (g (Q.iterate g n))) :
    h (P.fix f hf) = k (Q.fix g hg) := by
  unfold Pointed.fix
  rw [hh.preserves, hk.preserves]
  exact F.sup_congr _ _ (funext (P.iterate_coherent Q (R := fun _ x y => h x = k y) base step))

/-- A strict continuous map commuting with two endomaps carries one least
fixed point to the other. -/
theorem Pointed.fix_fusion
    {α : Type u} {β : Type v} {D : CPO α} {E : CPO β}
    (P : Pointed D) (Q : Pointed E)
    {f : α → α} {g : β → β} {h : α → β}
    (hf : D.Continuous D f) (hg : E.Continuous E g) (hh : D.Continuous E h)
    (strict : h P.bottom = Q.bottom) (square : ∀ x, h (f x) = g (h x)) :
    h (P.fix f hf) = Q.fix g hg :=
  P.fix_coherent Q hf hg hh (CPO.Continuous.identity E) strict
    (fun _ equal => (square _).trans (congrArg g equal))

@[expose] def Pointed.powerset (α : Type u) : Pointed (CPO.powerset α) where
  bottom := fun _ => False
  below := fun _ _ h => h.elim

end

end Probability.Domain
