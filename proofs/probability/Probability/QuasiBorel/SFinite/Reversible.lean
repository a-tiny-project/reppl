module

public import Probability.QuasiBorel.SFinite.Scale
public import Probability.QuasiBorel.SFinite.Strength

set_option autoImplicit false

/-!
# Reversible kernels on quasi-Borel laws

The joint law of a law and a kernel on one space holds a state beside the
kernel's draw from it (`joint`). Its second marginal is the law bound to the
kernel (`joint_second`), and, for a kernel of mass one, its first marginal is
the law (`joint_first`). A kernel is reversible for a law when the joint law
is symmetric (`Reversible`), and a law is invariant under a reversible kernel
of mass one (`Reversible.invariant`).

Everything is an equation of laws in the monad. No kernel is asked to be
s-finite as a measurable kernel, and no function to be measurable for a
product of induced sigma-algebras: the joint law is a law on the quasi-Borel
product.
-/

namespace Probability.QuasiBorel.SFinite

public section

open Probability.Measure hiding Space

universe u v

/-- Left strength followed by the first projection, at a law of mass one,
is the point. -/
theorem strength_first {left : Space.{0, u} realSource} {right : Space.{0, v} realSource}
    (point : left.Carrier) (law : Law right) (normalized : Measure.IsProbability law.val) :
    map (Space.first left right) (strength left right (point, law)) = pure left point := by
  have composed : map (Space.first left right) (strength left right (point, law)) =
      map (Hom.comp (Space.first left right) (Space.pairLeft left right point)) law := by
    rw [map_comp]
    rfl
  have constant : Hom.comp (unit left)
      (Hom.comp (Space.first left right) (Space.pairLeft left right point)) =
        Hom.constant right (object left) (pure left point) :=
    Hom.ext fun _ => rfl
  rw [composed]
  change bind law (Hom.comp (unit left)
    (Hom.comp (Space.first left right) (Space.pairLeft left right point))) = _
  rw [constant]
  exact bind_probability_const law normalized (pure left point)

variable {space : Space.{0, u} realSource}

/-- The joint law of a state and its successor: a state drawn from the law,
beside a draw from the kernel there. -/
@[expose] noncomputable def joint (law : Law space) (kernel : Hom space (object space)) :
    Law (Space.product space space) :=
  bind law (Hom.comp (strength space space) (Space.pair (Hom.identity space) kernel))

/-- The successor's marginal is the law bound to the kernel. -/
theorem joint_second (law : Law space) (kernel : Hom space (object space)) :
    map (Space.second space space) (joint law kernel) = bind law kernel := by
  unfold joint
  rw [map_bind]
  exact bind_congr rfl fun point => strength_second point (kernel point)

/-- The state's marginal is the law, under a kernel of mass one. -/
theorem joint_first (law : Law space) (kernel : Hom space (object space))
    (markov : ∀ point, Measure.IsProbability (kernel point).val) :
    map (Space.first space space) (joint law kernel) = law := by
  unfold joint
  rw [map_bind]
  exact (bind_congr rfl fun point => strength_first point (kernel point) (markov point)).trans
    (bind_unit law)

/-- A kernel is reversible for a law when their joint law is symmetric. -/
@[expose] def Reversible (law : Law space) (kernel : Hom space (object space)) : Prop :=
  map (Space.swap space space) (joint law kernel) = joint law kernel

/-- DETAILED BALANCE. A law is invariant under a reversible kernel of mass
one. -/
theorem Reversible.invariant {law : Law space} {kernel : Hom space (object space)}
    (reversible : Reversible law kernel)
    (markov : ∀ point, Measure.IsProbability (kernel point).val) :
    bind law kernel = law := by
  have projected : Hom.comp (Space.second space space) (Space.swap space space) =
      Space.first space space :=
    Hom.ext fun _ => rfl
  have swapped : map (Space.second space space) (map (Space.swap space space) (joint law kernel)) =
      map (Space.first space space) (joint law kernel) := by
    rw [← Hom.comp_apply, ← map_comp, projected]
  exact (joint_second law kernel).symm.trans
    ((congrArg (fun joined => map (Space.second space space) joined) (Eq.symm reversible)).trans
      (swapped.trans (joint_first law kernel markov)))

end

end Probability.QuasiBorel.SFinite
