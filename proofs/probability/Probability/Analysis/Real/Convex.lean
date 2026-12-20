module

public import Probability.Analysis.Real.Monotone
import Probability.Real.Grind

set_option autoImplicit false

namespace Probability.Analysis.Real

open Probability.Real Probability.Real.Construction.Dedekind

noncomputable section

public theorem le_of_hasDerivative_nonnegative_closed
    {f df : selection.Carrier → selection.Carrier} {a b : selection.Carrier} (hab : le a b)
    (diff : ∀ t, HasDerivative f t (df t))
    (nonneg : ∀ t, lt a t → lt t b → le zero (df t)) :
    le (f a) (f b) := by
  by_cases heq : a = b
  · subst heq
    exact le_refl _
  have hlt : lt a b := ⟨hab, fun hba => heq (le_antisymm hab hba)⟩
  apply le_of_le_add_positive
  intro err herr
  have pos := half_positive herr
  obtain ⟨ra,hra,ha⟩ := hasDerivative_continuous (diff a) (half err) pos
  obtain ⟨rb,hrb,hb⟩ := hasDerivative_continuous (diff b) (half err) pos
  obtain ⟨r,hr,hra',hrb'⟩ := small_positive hra hrb
  obtain ⟨width,hw,hwr,hwg⟩ := small_positive hr (sub_positive_iff.mpr hlt)
  let δ := half width
  have hδ : lt zero δ := half_positive hw
  have e : add δ δ = width := add_half width
  have sl : lt (abs δ) ra := by
    rw [abs_of_nonnegative (le_of_lt hδ)]
    real_grind
  have sr : lt (abs (neg δ)) rb := by
    rw [abs_neg,abs_of_nonnegative (le_of_lt hδ)]
    real_grind
  have l := le_of_lt (abs_lt.mp (ha δ (nonzero_of_positive hδ) sl)).1
  have r' := le_of_lt (abs_lt.mp (hb (neg δ) (by intro h; real_grind) sr)).2
  have step := le_of_hasDerivative_nonnegative (fun t _ _ => diff t) nonneg
    (show lt a (add a δ) by real_grind) (show lt (add b (neg δ)) b by real_grind)
    (show le (add a δ) (add b (neg δ)) by real_grind)
  have := add_half err
  real_grind

public theorem le_of_hasDerivative_nonpositive_closed
    {f df : selection.Carrier → selection.Carrier} {a b : selection.Carrier} (hab : le a b)
    (diff : ∀ t, HasDerivative f t (df t))
    (nonpos : ∀ t, lt a t → lt t b → le (df t) zero) :
    le (f b) (f a) := by
  have h := le_of_hasDerivative_nonnegative_closed (f := fun t => neg (f t))
    (df := fun t => neg (df t)) hab
    (fun t => hasDerivative_neg (diff t))
    (fun t ha hb => by have := nonpos t ha hb; real_grind)
  real_grind

public theorem supporting_line
    {f df : selection.Carrier → selection.Carrier}
    (diff : ∀ t, HasDerivative f t (df t))
    (mono : ∀ a b, le a b → le (df a) (df b)) (x y : selection.Carrier) :
    le (add (f x) (mul (df x) (sub y x))) (f y) := by
  let g := fun t => sub (f t) (mul (df x) t)
  have dg (t) : HasDerivative g t (sub (df t) (df x)) := by
    have h := hasDerivative_sub (diff t) (hasDerivative_smul (df x) (hasDerivative_identity t))
    rw [mul_one] at h
    exact h
  have result : le (g x) (g y) := by
    rcases le_total x y with h|h
    · exact le_of_hasDerivative_nonnegative_closed h dg
        (fun t ht _ => sub_nonnegative (mono x t (le_of_lt ht)))
    · exact le_of_hasDerivative_nonpositive_closed h dg
        (fun t _ ht => by have := mono t x (le_of_lt ht); real_grind)
  unfold g at result
  real_grind

end

end Probability.Analysis.Real
