import RePPL.Ch.Finite.Sound.Free
import RePPL.Ch.Finite.Sound.Enumerate
import Trust.Claim

/-! # Trusted certificates

A code environment binds the values the evaluator's tables produced, with
`Cert.trusted` certificates that accept every application. That trust is
earned where a value enters a table: `Cert.full` checks a function at every
key of its finite argument type. `represents_trusted_of_full` states that the
check suffices: a represented value whose certificate is full is represented
under the trusted certificate too, because every argument it can be applied to
is one of the keys the check visited.

With trust established, an accepted value at a first-order result evaluates to
the real value its embedding names (`eval_embed`).
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite

open RePPL.Ch.Semantics
open Problib.Measure Problib.Real Problib.Probability

/-- A represented value whose certificate is full is represented under the
trusted certificate. -/
@[trust_claim] theorem Cert.represents_trusted_of_full : (ty : Ty) → (value : ty.denote base) →
    (cert : Cert ty) → (real : ty.denote Semantics.base) →
    Cert.full ty value cert = true → Represents ty value cert real →
      Represents ty value (Cert.trusted ty) real
  | .unit, _, _, _, _, represented
  | .bool, _, _, _, _, represented
  | .atom, _, _, _, _, represented
  | .nat, _, _, _, _, represented
  | .real, _, _, _, _, represented
  | .nnreal, _, _, _, _, represented
  | .positive, _, _, _, _, represented
  | .unitInterval, _, _, _, _, represented
  | .index _, _, _, _, _, represented
  | .thunk _ _, _, _, _, _, represented => represented
  | .product left right, value, cert, real, full, represented => by
      simp only [Cert.full, Bool.and_eq_true] at full
      exact ⟨Cert.represents_trusted_of_full left _ _ _ full.1 represented.1,
        Cert.represents_trusted_of_full right _ _ _ full.2 represented.2⟩
  | .sum left right, value, cert, real, full, represented => by
      cases value with
      | inl value =>
          cases real with
          | inl real =>
              exact Cert.represents_trusted_of_full left value cert.1 real
                (by simp only [Cert.full] at full; exact full) represented
          | inr _ => exact represented.elim
      | inr value =>
          cases real with
          | inl _ => exact represented.elim
          | inr real =>
              exact Cert.represents_trusted_of_full right value cert.2 real
                (by simp only [Cert.full] at full; exact full) represented
  | .arrow argument result, function, cert, real, full, represented => by
      intro exactArgument argumentCert realArgument argumentRepresented resultCert trusted
      cases trusted
      simp only [Cert.full] at full
      split at full
      · cases full
      · rename_i key _
        split at full
        · cases full
        · rename_i keys listed
          have member := (enumerate_lists key.countable listed).complete exactArgument
          have point := List.all_eq_true.mp full exactArgument member
          split at point
          · rename_i pointCert pointFound
            have keyRepresented := represents_cert_irrelevant argument
              (Key.functional_false key) _ _ (Cert.default argument) _ argumentRepresented
            exact Cert.represents_trusted_of_full result _ pointCert _ point
              (represented exactArgument _ realArgument keyRepresented pointCert pointFound)
          · cases point
  | .tensor shape element, value, cert, real, full, represented => by
      intro index
      cases plain : functional element
      · exact represents_cert_irrelevant element plain _ _ _ _ (represented index)
      · simp only [Cert.full, plain, Bool.not_true, Bool.false_or] at full
        exact Cert.represents_trusted_of_full element _ _ _
          (List.all_eq_true.mp full index (Shape.mem_enumerate _ index)) (represented index)
  | .list element, values, cert, reals, full, represented => by
      obtain ⟨fallback, certs⟩ := cert
      show ListRepresents _ (Cert.trusted element) values [] reals
      change ListRepresents _ fallback values certs reals at represented
      simp only [Cert.full] at full
      induction values generalizing certs reals with
      | nil =>
          cases reals with
          | nil => trivial
          | cons _ _ => exact represented.elim
      | cons head tail induction =>
          cases reals with
          | nil => exact represented.elim
          | cons realHead realTail =>
              cases plain : functional element
              · have tailFull : (!functional element ||
                    Cert.fullList (fun value cert => Cert.full element value cert) fallback tail
                      certs.tail) = true := by
                  simp only [plain, Bool.not_false, Bool.true_or]
                refine ⟨represents_cert_irrelevant element plain _ _ _ _ represented.1, ?_⟩
                first
                  | exact induction _ _ represented.2 tailFull
                  | exact induction _ _ tailFull represented.2
              · simp only [plain, Bool.not_true, Bool.false_or, Cert.fullList,
                  Bool.and_eq_true] at full
                have tailFull : (!functional element ||
                    Cert.fullList (fun value cert => Cert.full element value cert) fallback tail
                      certs.tail) = true := by
                  simp only [plain, Bool.not_true, Bool.false_or]
                  exact full.2
                refine ⟨Cert.represents_trusted_of_full element _ _ _ full.1 represented.1, ?_⟩
                first
                  | exact induction _ _ represented.2 tailFull
                  | exact induction _ _ tailFull represented.2

/-- At a first-order result, the real value of an accepted value at an
embedded environment is the embedding of its evaluated value. -/
@[trust_claim] theorem eval_embed {context : Ctx} {ty : Ty} (environment : FirstOrderContext context)
    (result : FirstOrder ty) (value : context ⊢ ty) (pure : Pure value)
    (exact : Env base context) (accepted : accepts value pure exact = true) :
    value.eval Semantics.base pure (embedEnv environment exact) =
      embed result (value.eval base pure exact) := by
  obtain ⟨cert, found, full | free⟩ := accepts_cases accepted
  · have represented := eval_represents value pure exact (EnvCert.trusted context)
      (embedEnv environment exact) (envRepresents_embedEnv environment exact) cert found
    exact (represents_iff_embed result _ _).mp
      (Cert.represents_trusted_of_full _ _ cert _ full represented)
  · exact (represents_iff_embed result _ _).mp
      (represents_trusted_of_comparisonFree value pure free exact (embedEnv environment exact)
        (envRepresents_embedEnv environment exact))

end RePPL.Ch.Finite
