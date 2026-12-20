module

public import RePPL.Ch.Meaning.Square
public import Probability.QuasiBorel.SFinite.Scale

@[expose] public section

set_option autoImplicit false

/-! # A joint law presented both ways

`Flips prior kernel root cond` says that the parent drawn from `prior` and then
the child from `kernel` is the child drawn from `root` and then the parent from
`cond`: one joint law of the pair (child, parent), presented in both orders. It
is one equation of s-finite laws and names no family or model. A conjugate
family proves it once.

The equation holds after any kernel that reads the pair (`Flips.read`). Read at
each coordinate it gives a kernel each way between the two marginals: `kernel`
carries the parent's law to the child's where `cond` is a probability
(`Flips.forward`), and `cond` carries the child's law to the parent's where
`kernel` is a probability (`Flips.backward`). So drawing the child and then the
parent given it leaves the parent's law invariant (`Flips.invariant`), and the
same step read at the child leaves the child's law invariant
(`Flips.invariant_child`). In the first the child is an auxiliary variable:
nothing of it remains in the target or the step's result.

Invariance is all that is said. A child that determines the parent gives the
step that does nothing. -/

namespace RePPL.Ch.Meaning.Square

open Probability Probability.QuasiBorel
open Probability.Measure (Measure)

variable {C P Y : Space.{0, 0} SFinite.realSource}

/-- **A joint law presented both ways.** The parent drawn from `prior` and
then the child from `kernel` is the child drawn from `root` and then the parent
from `cond`. -/
def Flips (prior : SFinite.Law P) (kernel : Hom P (SFinite.object C)) (root : SFinite.Law C)
    (cond : Hom C (SFinite.object P)) : Prop :=
  SFinite.bind prior (SFinite.bindContext kernel (Hom.comp (SFinite.unit _) (Space.swap _ _))) =
    SFinite.bind root (SFinite.bindContext cond (SFinite.unit _))

/-- The parent then the child, read by a kernel of both. -/
theorem parentFirst_bind (prior : SFinite.Law P) (kernel : Hom P (SFinite.object C))
    (read : Hom (Space.product C P) (SFinite.object Y)) :
    SFinite.bind
        (SFinite.bind prior
          (SFinite.bindContext kernel (Hom.comp (SFinite.unit _) (Space.swap _ _)))) read =
      SFinite.bind prior (SFinite.bindContext kernel (Hom.comp read (Space.swap _ _))) := by
  rw [SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun parent => ?_
  show SFinite.bind
      (SFinite.bindContext kernel (Hom.comp (SFinite.unit _) (Space.swap _ _)) parent) read = _
  rw [SFinite.bindContext_apply, SFinite.bindContext_apply, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun child => ?_
  show SFinite.bind (SFinite.pure _ (child, parent)) read = read (child, parent)
  exact SFinite.pure_bind _ _

/-- The child then the parent, read by a kernel of both. -/
theorem childFirst_bind (root : SFinite.Law C) (cond : Hom C (SFinite.object P))
    (read : Hom (Space.product C P) (SFinite.object Y)) :
    SFinite.bind (SFinite.bind root (SFinite.bindContext cond (SFinite.unit _))) read =
      SFinite.bind root (SFinite.bindContext cond read) := by
  rw [SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun child => ?_
  show SFinite.bind (SFinite.bindContext cond (SFinite.unit _) child) read = _
  rw [SFinite.bindContext_apply, SFinite.bindContext_apply, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun parent => ?_
  show SFinite.bind (SFinite.pure _ (child, parent)) read = read (child, parent)
  exact SFinite.pure_bind _ _

/-- A flip holds after any kernel of the parent and the child. -/
theorem Flips.read {prior : SFinite.Law P} {kernel : Hom P (SFinite.object C)}
    {root : SFinite.Law C} {cond : Hom C (SFinite.object P)} (flips : Flips prior kernel root cond)
    (read : Hom (Space.product C P) (SFinite.object Y)) :
    SFinite.bind prior (SFinite.bindContext kernel (Hom.comp read (Space.swap _ _))) =
      SFinite.bind root (SFinite.bindContext cond read) :=
  (parentFirst_bind prior kernel read).symm.trans
    ((congrArg (fun law => SFinite.bind law read) flips).trans (childFirst_bind root cond read))

/-- **The child's kernel carries the parent's law to the child's**, when the
conditional is a probability at every child. -/
theorem Flips.forward {prior : SFinite.Law P} {kernel : Hom P (SFinite.object C)}
    {root : SFinite.Law C} {cond : Hom C (SFinite.object P)} (flips : Flips prior kernel root cond)
    (condMarkov : ∀ child, Measure.IsProbability (cond child).val) :
    SFinite.bind prior kernel = root := by
  have read := flips.read (Hom.comp (SFinite.unit C) (Space.first C P))
  have left : SFinite.bind prior
        (SFinite.bindContext kernel
          (Hom.comp (Hom.comp (SFinite.unit C) (Space.first C P)) (Space.swap _ _))) =
      SFinite.bind prior kernel := by
    refine SFinite.bind_congr rfl fun parent => ?_
    rw [SFinite.bindContext_apply]
    exact (SFinite.bind_congr rfl fun _ => rfl).trans (SFinite.bind_unit (kernel parent))
  have right : SFinite.bind root
        (SFinite.bindContext cond (Hom.comp (SFinite.unit C) (Space.first C P))) = root := by
    refine (SFinite.bind_congr rfl fun child => ?_).trans (SFinite.bind_unit root)
    rw [SFinite.bindContext_apply]
    exact (SFinite.bind_congr rfl fun _ => rfl).trans
      (SFinite.bind_probability_const (cond child) (condMarkov child) (SFinite.pure C child))
  exact left.symm.trans (read.trans right)

/-- **The conditional carries the child's law to the parent's**, when the
child's kernel is a probability at every parent. -/
theorem Flips.backward {prior : SFinite.Law P} {kernel : Hom P (SFinite.object C)}
    {root : SFinite.Law C} {cond : Hom C (SFinite.object P)} (flips : Flips prior kernel root cond)
    (kernelMarkov : ∀ parent, Measure.IsProbability (kernel parent).val) :
    SFinite.bind root cond = prior := by
  have read := flips.read (Hom.comp (SFinite.unit P) (Space.second C P))
  have left : SFinite.bind prior
        (SFinite.bindContext kernel
          (Hom.comp (Hom.comp (SFinite.unit P) (Space.second C P)) (Space.swap _ _))) = prior := by
    refine (SFinite.bind_congr rfl fun parent => ?_).trans (SFinite.bind_unit prior)
    rw [SFinite.bindContext_apply]
    exact (SFinite.bind_congr rfl fun _ => rfl).trans
      (SFinite.bind_probability_const (kernel parent) (kernelMarkov parent)
        (SFinite.pure P parent))
  have right : SFinite.bind root
        (SFinite.bindContext cond (Hom.comp (SFinite.unit P) (Space.second C P))) =
      SFinite.bind root cond := by
    refine SFinite.bind_congr rfl fun child => ?_
    rw [SFinite.bindContext_apply]
    exact (SFinite.bind_congr rfl fun _ => rfl).trans (SFinite.bind_unit (cond child))
  exact right.symm.trans (read.symm.trans left)

/-- **An auxiliary variable's step.** Drawing the child and then the parent
given it leaves the parent's law invariant. -/
theorem Flips.invariant {prior : SFinite.Law P} {kernel : Hom P (SFinite.object C)}
    {root : SFinite.Law C} {cond : Hom C (SFinite.object P)} (flips : Flips prior kernel root cond)
    (kernelMarkov : ∀ parent, Measure.IsProbability (kernel parent).val)
    (condMarkov : ∀ child, Measure.IsProbability (cond child).val) :
    SFinite.bind prior (Hom.comp (SFinite.extend cond) kernel) = prior := by
  rw [← SFinite.bind_assoc, flips.forward condMarkov, flips.backward kernelMarkov]

/-- The same step read at the child: the parent given the child and then the
child again leaves the child's law invariant. -/
theorem Flips.invariant_child {prior : SFinite.Law P} {kernel : Hom P (SFinite.object C)}
    {root : SFinite.Law C} {cond : Hom C (SFinite.object P)} (flips : Flips prior kernel root cond)
    (kernelMarkov : ∀ parent, Measure.IsProbability (kernel parent).val)
    (condMarkov : ∀ child, Measure.IsProbability (cond child).val) :
    SFinite.bind root (Hom.comp (SFinite.extend kernel) cond) = root := by
  rw [← SFinite.bind_assoc, flips.backward kernelMarkov, flips.forward condMarkov]

end RePPL.Ch.Meaning.Square
