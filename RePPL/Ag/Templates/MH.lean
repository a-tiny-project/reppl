import RePPL.Ag.Templates.Involutive
import RePPL.Ag.Templates.InvolutiveSimplify

/-! The Metropolis–Hastings template: the involutive template at the swap.

One step from a state `x` draws `y` from the proposal `q x`, reads the forward
flux `F(x, y) = q(y ∣ x) · w(x)` and the reverse flux `F(y, x)`, draws a
Uniform `u`, and moves to `y` when `u · F(x, y) < F(y, x)`. Here `w` is the
target's density and `q(y ∣ x)` the proposal's, both against one reference
`ν`. No division appears, so a state of zero flux accepts every move whose
reverse flux is positive, and no reversibility of `q` is assumed.

`mh` is `involutive` (`Templates/Involutive.lean`) with the proposal as the
auxiliary kernel, the swap `(x, y) ↦ (y, x)` as the involution, and `ν` as
both references. The swap is an involution by computation and preserves
`ν ⊗ ν` by Problib's `Measure.prod_swap`, so the instance discharges the
involutive template's obligations itself. The involutive body binds the
swapped pair and its projections after the proposal and the forward flux. The
certified spine simplifier inlines them and keeps the proposal and the forward
flux as written, and `Code.hastingsStep_eq` proves the result is
`Code.hastingsStep` for every proposal and density code. The answer is
re-exhibited as that step (`simplifiedInvariant`), so the delivered program is
`Code.hastingsStep` with the density exhibits in its holes:

* the parameter is the proposal `q`, Church code over the state;
* the target's density premise is a `ChurchDensityCodeAnswer` for the target
  model against `ν`, whose exhibit fills `w`;
* the proposal's density premise is a `ChurchDensityCodeAnswer` for `q` over
  the state and the parameters, against `ν` read at the parameters through
  the first projection, whose exhibit fills `q(y ∣ x)`.

The one reference binder is `reference`, `ν`. Its s-finiteness is an
instance binder (`SFiniteReference`), so the call against Lebesgue measure
opens no goal. The answer is indexed by the target model: its exhibit is a
Markov step whose section at every parameter leaves the model's measure
invariant (`invariantRequest`, shared with rejuvenation in
`Templates/Requests.lean`).
-/

set_option autoImplicit false

namespace RePPL.Ch

/-- The reverse flux reads the target's density at the proposal, beneath the
forward flux. -/
def Renaming.hastingsReverseTarget {context : Ctx} {ty : Ty} :
    Renaming (ty :: context) (.nnreal :: ty :: ty :: context) :=
  Renaming.skip .nnreal (Renaming.lift (Renaming.weaken ty))

/-- The reverse flux reads the proposal's density at the current state from
the proposal, beneath both of the target's readings. -/
def Renaming.hastingsReverseProposal {context : Ctx} {ty : Ty} :
    Renaming (ty :: ty :: context) (.nnreal :: .nnreal :: ty :: ty :: context) :=
  Renaming.extend
    (Renaming.extend
      (Renaming.skip .nnreal (Renaming.skip .nnreal (Renaming.skip ty (Renaming.weaken ty))))
      (.tail (.tail .head)))
    (.tail (.tail (.tail .head)))

/-- The forward flux `q(y ∣ x) · w(x)` over the proposal `y` above the current
state `x`: the target's density code read at `x`, then the proposal's density
code read at `y` from `x`, then their product. -/
def Code.hastingsFlux {context : Ctx} {ty : Ty}
    (targetDensity : (context, ty) ⊢ Prob ℝ≥0) (proposalDensity : (context, ty, ty) ⊢ Prob ℝ≥0) :
    (context, ty, ty) ⊢ Prob ℝ≥0 :=
  .bind (targetDensity.weaken ty)
    (.bind (proposalDensity.weaken .nnreal) (.ret (.nnrealMul (.var .head) (.var (.tail .head)))))

/-- The reverse flux `q(x ∣ y) · w(y)` beneath the forward flux: the same
product, read with the proposal and the current state exchanged. -/
def Code.hastingsReverse {context : Ctx} {ty : Ty}
    (targetDensity : (context, ty) ⊢ Prob ℝ≥0) (proposalDensity : (context, ty, ty) ⊢ Prob ℝ≥0) :
    (context, ty, ty, ℝ≥0) ⊢ Prob ℝ≥0 :=
  .bind (targetDensity.rename Renaming.hastingsReverseTarget)
    (.bind (proposalDensity.rename Renaming.hastingsReverseProposal)
      (.ret (.nnrealMul (.var .head) (.var (.tail .head)))))

/-- Move to the proposal when `u · F(x, y) < F(y, x)`, and otherwise stay. The
context holds `u`, the reverse flux, the forward flux, the proposal and the
current state, in that order. -/
def Code.hastingsMove {context : Ctx} {ty : Ty} : (context, ty, ty, ℝ≥0, ℝ≥0, 𝕀) ⊢ ty :=
  .ite (.realLt
      (.realMul (.intervalToReal (.var .head)) (.nnrealToReal (.var (.tail (.tail .head)))))
      (.nnrealToReal (.var (.tail .head))))
    (.var (.tail (.tail (.tail .head)))) (.var (.tail (.tail (.tail (.tail .head)))))

/-- One Metropolis–Hastings step from the state at `.head`, with the proposal
and both densities as holes: draw the proposal, read both fluxes, and move on
a Uniform draw. It is the program `mh` delivers. -/
def Code.hastingsStep {context : Ctx} {ty : Ty} (proposal : (context, ty) ⊢ Prob ty)
    (targetDensity : (context, ty) ⊢ Prob ℝ≥0) (proposalDensity : (context, ty, ty) ⊢ Prob ℝ≥0) :
    (context, ty) ⊢ Prob ty :=
  .bind proposal
    (.bind (Code.hastingsFlux targetDensity proposalDensity)
      (.bind (Code.hastingsReverse targetDensity proposalDensity)
        (.bind Uniform (.ret Code.hastingsMove))))

/-- The swap of the proposal above the current state. -/
def Val.swap {context : Ctx} {ty : Ty} : Val (ty :: ty :: context) (.product ty ty) :=
  .pair (.var .head) (.var (.tail .head))

theorem Val.swap_pure {context : Ctx} {ty : Ty} (total : ty.total = true) :
    Pure (Val.swap (context := context) (ty := ty)) := by
  change Phrase.admitted _ = true
  simp_all [Val.swap, Phrase.admitted]

/-- Code read through one renaming, then substituted, is the code read through
another renaming when the substitution sends each variable the first reads to
the variable the second names. -/
theorem Phrase.subst_rename_var {source middle target : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) (first : Renaming source middle)
    (substitution : Substitution middle target) (second : Renaming source target)
    (reads : ∀ {ty : Ty} (boundVar : Var source ty),
      substitution (first boundVar) = .var (second boundVar)) :
    (phrase.rename first).subst substitution = phrase.rename second := by
  have same : @Substitution.preRename source middle target first substitution =
      @Substitution.ofRenaming source target second := by
    funext ty boundVar
    exact reads boundVar
  rw [Phrase.subst_rename, same, Phrase.subst_ofRenaming]

/-- The involutive body at the swap, with its spine simplified after the
proposal and the forward flux, is the Hastings step for every proposal and
both density codes. The swapped pair and its projections are inlined, so the
reverse flux reads the densities through the Hastings renamings. -/
theorem Code.hastingsStep_eq {context : Ctx} {ty : Ty} (proposal : (context, ty) ⊢ Prob ty)
    (targetDensity : (context, ty) ⊢ Prob ℝ≥0) (proposalDensity : (context, ty, ty) ⊢ Prob ℝ≥0) :
    (RePPL.Ag.Templates.involutive.body proposal Val.swap targetDensity proposalDensity).spineAfter
      2 = Code.hastingsStep proposal targetDensity proposalDensity := by
  rw [Code.involutiveStep_eq]
  refine congr (congrArg (fun (target : (context, ty, ty, ℝ≥0) ⊢ Prob ℝ≥0)
      (auxiliary : (context, ty, ty, ℝ≥0, ℝ≥0) ⊢ Prob ℝ≥0) =>
    Phrase.bind proposal (.bind (Code.hastingsFlux targetDensity proposalDensity)
      (.bind (.bind target (.bind auxiliary (.ret (.nnrealMul (.var .head) (.var (.tail .head))))))
        (.bind Uniform (.ret Code.hastingsMove))))) ?_) ?_
  all_goals
    refine Phrase.subst_rename_var _ _ _ _ fun boundVar => ?_
    rcases boundVar with _ | _ | _ <;> rfl

namespace Semantics

theorem swap_measurable {context : Ctx} {ty : Ty} (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    ValueMeasurable (FirstOrderContext.cons result (FirstOrderContext.cons result environment))
      (FirstOrder.product result result) Val.swap (Val.swap_pure result.total) := by
  intro set
  exact ValueMeasurable.pair (ValueMeasurable.var _ .head) (ValueMeasurable.var _ (.tail .head))

end Semantics

end RePPL.Ch

namespace RePPL.Ag.Templates

open Problib.Measure
open Ch Ch.Semantics

/-- The Metropolis–Hastings template. The proposal `q` is the parameter. The
target's density against `reference` and the proposal's density against the
same reference, read at the parameter beneath the state, are the premises,
and their exhibits fill the step's holes. The reference's s-finiteness is
found by instance search. The contract is the involutive template's at the
swap, delivered as the Hastings step its simplified body equals: the step
leaves the model's measure invariant at every parameter. -/
template mh {X} {model : X} : InvariantSampler model where
  parameters  (proposal : X ⊢ Prob X) {reference : Measure X}
  premises    (targetDensity : Density model reference)
              (proposalDensity : Density proposal reference)
              (modelMeaning : Interpreted model)
              (proposalMeaning : Interpreted proposal)
  obligations [referenceFinite : SFiniteReference reference]
  contract    from simplifiedInvariant 2
                (involutive proposal Val.swap targetDensity proposalDensity modelMeaning
                  proposalMeaning
                  (Val.swap_pure ⌊X⌋.total) (swap_measurable environment ⌊X⌋)
                  (fun _ _ => rfl)
                  (fun parameter => Measure.prod_swap (referenceFinite.finite parameter)
                    (referenceFinite.finite parameter)))
                (Code.hastingsStep proposal targetDensity.exhibit proposalDensity.exhibit)
                (Code.hastingsStep_eq proposal targetDensity.exhibit proposalDensity.exhibit)

end RePPL.Ag.Templates
