module

public import Probability.QuasiBorel.SFinite.Iteration
meta import Trust.Claim

set_option autoImplicit false

/-!
# Transfer between least fixed points

`least_transfer` carries a relation from the least fixed point of one positive
map to that of another, which may act on different spaces. The relation must
hold at the empty family. One step of the two operators must carry it, read at
their finite unfoldings. Limits of represented cumulative chains must preserve
it. Reading the step at the unfoldings lets a consumer use facts it knows only
about them, such as the safety of a loop body at each approximant.

`least_congr_related` is its pointwise case: operators that keep equality at
related points have least laws equal there. `least_congr_operator` is the case
of one space and equal operators.

`least_extend` puts a fixed kernel after the first least fixed point and a
fixed input map before the second, and proves its own limit law by monotone
convergence; `least_map` is its pushforward case. `least_sandwich` needs no
step equation: for a stuttering simulation, it bounds the unfoldings against
each other at depths `n` and `k·n` and takes suprema. `least_equalize`
equates two readings of the least fixed points, one of each, into indexed laws
on a common space: readings that agree at every unfolding and preserve
represented limits setwise agree at the least fixed points.
`least_equalize_step` gets agreement at the unfoldings from zero and one step,
and `least_commute` is that case where the second reading is the identity. `extend_continuous` and `mixture_continuous` discharge the limit
premise for a reading that binds a fixed kernel after the family, and for a
mixture of such readings over a law.
-/

namespace Probability.QuasiBorel.SFinite

public section

open Probability.Measure hiding Space
open Probability.Real (ENNReal)

universe u v w z a b c

variable {X : Space.{0, u} realSource} {Y : Space.{0, v} realSource}
  {U : Space.{0, w} realSource} {V : Space.{0, z} realSource}

/-- A relation that holds at zero, survives one step at the unfoldings, and
survives limits of represented cumulative chains relates the least fixed
points. -/
@[trust_claim] theorem least_transfer (F : PositiveMap X Y X Y) (G : PositiveMap U V U V)
    (related : FamilyHom X Y → FamilyHom U V → Prop)
    (zero : related (zeroFamily X Y) (zeroFamily U V))
    (step : ∀ n, related (unroll F n) (unroll G n) →
      related (F.operator (unroll F n)) (G.operator (unroll G n)))
    (limit : ∀ d e, (∀ n, related (prefixSum d n) (prefixSum e n)) →
      related (sum d) (sum e)) :
    related (least F) (least G) := by
  have unfolded : ∀ n, related (unroll F n) (unroll G n) := by
    intro n
    induction n with
    | zero => exact zero
    | succ n ih => exact step n ih
  exact limit (increments F) (increments G) fun n => by
    rw [← unroll_eq_prefix, ← unroll_eq_prefix]
    exact unfolded n

/-- Two operators that keep equality at related points have least laws equal
there. -/
@[trust_claim] theorem least_congr_related (F : PositiveMap X Y X Y) (G : PositiveMap U Y U Y)
    (related : X.Carrier → U.Carrier → Prop)
    (step : ∀ f g, (∀ x u, related x u → f x = g u) →
      ∀ x u, related x u → F.operator f x = G.operator g u)
    (x : X.Carrier) (u : U.Carrier) (relatedPoints : related x u) :
    least F x = least G u :=
  least_transfer F G (fun f g => ∀ x u, related x u → f x = g u)
    (fun _ _ _ => rfl) (fun _ unfolded => step _ _ unfolded)
    (fun d e prefixes x u relatedPoints => by
      apply Law.ext
      apply Measure.ext
      intro A hA
      rw [sum_eq_prefix_sup d x @hA, sum_eq_prefix_sup e u @hA]
      exact congrArg ENNReal.iSup (funext fun n =>
        congrArg (fun law : Law Y => law.val A) (prefixes n x u relatedPoints)))
    x u relatedPoints

/-- The least law depends on the operator, not its chosen increment certificate. -/
@[trust_claim] theorem least_congr_operator (F G : PositiveMap X Y X Y)
    (equal : F.operator = G.operator) : least F = least G :=
  Hom.ext fun x => least_congr_related F G Eq (fun f g agree x u same => by
    subst same
    rw [equal, Hom.ext fun y => agree y y rfl]) x x rfl

/-- A fixed kernel after the first least fixed point and a fixed input map
before the second: one step at the unfoldings carries the square to the least
fixed points. -/
@[trust_claim] theorem least_extend (F : PositiveMap X Y X Y) (G : PositiveMap U V U V)
    (kernel : Hom Y (object V)) (input : Hom X U)
    (step : ∀ n, Hom.comp (extend kernel) (unroll F n) = Hom.comp (unroll G n) input →
      Hom.comp (extend kernel) (F.operator (unroll F n)) =
        Hom.comp (G.operator (unroll G n)) input) :
    Hom.comp (extend kernel) (least F) = Hom.comp (least G) input := by
  refine least_transfer F G (fun f g => Hom.comp (extend kernel) f = Hom.comp g input)
    (Hom.ext fun _ => zero_bind kernel) step fun d e
      (related : ∀ n, Hom.comp (extend kernel) (prefixSum d n) = Hom.comp (prefixSum e n) input) =>
        ?_
  show Hom.comp (extend kernel) (sum d) = Hom.comp (sum e) input
  apply Hom.ext
  intro x
  apply Law.ext
  apply Measure.ext
  intro A hA
  change (bind (sum d x) kernel).val A = (sum e (input x)).val A
  rw [bind_val, Measure.bind_apply _ _ @hA, lintegral_sum, sum_eq_prefix_sup e (input x) @hA]
  unfold ENNReal.tsum
  apply congrArg ENNReal.iSup
  funext n
  have equal := congrArg (fun f : Hom X (object V) => (f x).val A) (related n)
  change (bind (prefixSum d n x) kernel).val A = (prefixSum e n (input x)).val A at equal
  rw [bind_val, Measure.bind_apply _ _ @hA, prefix_lintegral] at equal
  exact equal

/-- Pushforward after the first least fixed point: the case of `least_extend`
at a Dirac kernel. -/
@[trust_claim] theorem least_map (F : PositiveMap X Y X Y) (G : PositiveMap U V U V)
    (result : Hom Y V) (input : Hom X U)
    (step : ∀ n, Hom.comp (map result) (unroll F n) = Hom.comp (unroll G n) input →
      Hom.comp (map result) (F.operator (unroll F n)) =
        Hom.comp (G.operator (unroll G n)) input) :
    Hom.comp (map result) (least F) = Hom.comp (least G) input :=
  least_extend F G (Hom.comp (unit V) result) input step

/-- A stuttering simulation. Read through a fixed kernel after the first map
and a fixed input map before the second, each unfolding of the second lies
below the first's unfolding at `k` times its depth, and each unfolding of the
first lies below the second least fixed point. Then the least fixed points
agree. Pushforward is the kernel `unit ∘ result`. -/
@[trust_claim] theorem least_sandwich (F : PositiveMap X Y X Y) (G : PositiveMap U V U V)
    (kernel : Hom Y (object V)) (input : Hom X U) (k : Nat)
    (lower : ∀ n, Below (Hom.comp (unroll G n) input)
      (Hom.comp (extend kernel) (unroll F (k * n))))
    (upper : ∀ n, Below (Hom.comp (extend kernel) (unroll F n)) (Hom.comp (least G) input)) :
    Hom.comp (extend kernel) (least F) = Hom.comp (least G) input := by
  apply Hom.ext
  intro x
  apply Law.ext
  apply Measure.ext
  intro A hA
  change (bind (least F x) kernel).val A = (least G (input x)).val A
  rw [bind_val, Measure.bind_apply _ _ @hA, least_lintegral, least_apply G (input x) @hA]
  apply ENNReal.le_antisymm
  · apply ENNReal.iSup_le
    intro n
    have bound := upper n x A @hA
    change ENNReal.le ((bind (unroll F n x) kernel).val A) ((least G (input x)).val A) at bound
    rw [bind_val, Measure.bind_apply _ _ @hA, least_apply G (input x) @hA] at bound
    exact bound
  · apply ENNReal.iSup_le
    intro n
    have bound := lower n x A @hA
    change ENNReal.le ((unroll G n (input x)).val A)
      ((bind (unroll F (k * n) x) kernel).val A) at bound
    rw [bind_val, Measure.bind_apply _ _ @hA] at bound
    exact ENNReal.le_trans bound
      (ENNReal.le_iSup (fun depth => lintegral (unroll F depth x).val _) (k * n))

/-- Two readings of families as indexed laws that agree at every unfolding and
preserve limits of represented cumulative chains setwise agree at the least
fixed points. -/
@[trust_claim] theorem least_equalize (F : PositiveMap X Y X Y) (G : PositiveMap U V U V)
    {ι : Type a} {Z : Space.{0, b} realSource}
    (left : FamilyHom X Y → ι → Law Z) (right : FamilyHom U V → ι → Law Z)
    (iterates : ∀ n, left (unroll F n) = right (unroll G n))
    (leftContinuous : ∀ d i A, Z.toMeasurable.Measurable A →
      (left (sum d) i).val A = ENNReal.iSup fun n => (left (prefixSum d n) i).val A)
    (rightContinuous : ∀ e i A, Z.toMeasurable.Measurable A →
      (right (sum e) i).val A = ENNReal.iSup fun n => (right (prefixSum e n) i).val A) :
    left (least F) = right (least G) := by
  refine least_transfer F G (fun f g => left f = right g) (iterates 0)
    (fun n _ => iterates (n + 1)) fun d e
      (related : ∀ n, left (prefixSum d n) = right (prefixSum e n)) => ?_
  show left (sum d) = right (sum e)
  funext i
  apply Law.ext
  apply Measure.ext
  intro A hA
  rw [leftContinuous d i A @hA, rightContinuous e i A @hA]
  exact congrArg ENNReal.iSup (funext fun n =>
    congrArg (fun law : Law Z => law.val A) (congrFun (related n) i))

/-- Readings that agree at zero and keep agreement through one step at the
unfoldings agree at every unfolding, so at the least fixed points. -/
@[trust_claim] theorem least_equalize_step (F : PositiveMap X Y X Y) (G : PositiveMap U V U V)
    {ι : Type a} {Z : Space.{0, b} realSource}
    (left : FamilyHom X Y → ι → Law Z) (right : FamilyHom U V → ι → Law Z)
    (zero : left (zeroFamily X Y) = right (zeroFamily U V))
    (step : ∀ n, left (unroll F n) = right (unroll G n) →
      left (F.operator (unroll F n)) = right (G.operator (unroll G n)))
    (leftContinuous : ∀ d i A, Z.toMeasurable.Measurable A →
      (left (sum d) i).val A = ENNReal.iSup fun n => (left (prefixSum d n) i).val A)
    (rightContinuous : ∀ e i A, Z.toMeasurable.Measurable A →
      (right (sum e) i).val A = ENNReal.iSup fun n => (right (prefixSum e n) i).val A) :
    left (least F) = right (least G) :=
  least_equalize F G left right (fun n => by
    induction n with
    | zero => exact zero
    | succ n ih => exact step n ih) leftContinuous rightContinuous

/-- A map of families that sends zero to zero, commutes with the operators at
the unfoldings, and preserves limits of represented cumulative chains sends
the first least fixed point to the second. -/
@[trust_claim] theorem least_commute (F : PositiveMap X Y X Y) (G : PositiveMap U V U V)
    (transfer : FamilyHom X Y → FamilyHom U V)
    (zero : transfer (zeroFamily X Y) = zeroFamily U V)
    (commute : ∀ n, transfer (F.operator (unroll F n)) = G.operator (transfer (unroll F n)))
    (continuous : ∀ d u A, V.toMeasurable.Measurable A →
      (transfer (sum d) u).val A = ENNReal.iSup fun n => (transfer (prefixSum d n) u).val A) :
    transfer (least F) = least G :=
  Hom.ext fun u => congrFun (least_equalize_step F G (fun f u => transfer f u) (fun g u => g u)
    (congrArg (fun f : FamilyHom U V => fun u => f u) zero)
    (fun n related => by
      have equal : transfer (unroll F n) = unroll G n := Hom.ext (congrFun related)
      show (fun u => transfer (F.operator (unroll F n)) u) = fun u => G.operator (unroll G n) u
      rw [commute n, equal])
    continuous (fun e u A hA => sum_eq_prefix_sup e u @hA)) u

/-- Binding a fixed kernel after the limit of a represented cumulative chain
gives the supremum of binding it after the prefixes. -/
@[trust_claim] theorem extend_continuous {Z : Space.{0, b} realSource} (d : Nat → FamilyHom X Y)
    (x : X.Carrier) (kernel : Hom Y (object Z)) {A : Set Z.Carrier}
    (hA : Z.toMeasurable.Measurable A) :
    (bind (sum d x) kernel).val A = ENNReal.iSup fun n => (bind (prefixSum d n x) kernel).val A := by
  rw [bind_val, Measure.bind_apply _ _ @hA, lintegral_sum]
  unfold ENNReal.tsum
  apply congrArg ENNReal.iSup
  funext n
  rw [bind_val, Measure.bind_apply _ _ @hA, prefix_lintegral]

/-- A mixture over a law of binds after the limit of a represented cumulative
chain is the supremum of the mixtures after its prefixes, by monotone
convergence. -/
@[trust_claim] theorem mixture_continuous {W : Space.{0, c} realSource} {Z : Space.{0, b} realSource}
    (law : Law W) (input : Hom W X) (kernel : Hom (Space.product W Y) (object Z))
    (d : Nat → FamilyHom X Y) {A : Set Z.Carrier} (hA : Z.toMeasurable.Measurable A) :
    (bind law (bindContext (Hom.comp (sum d) input) kernel)).val A =
      ENNReal.iSup fun n =>
        (bind law (bindContext (Hom.comp (prefixSum d n) input) kernel)).val A := by
  have pointwise : (fun w => (bindContext (Hom.comp (sum d) input) kernel w).val A) =
      fun w => ENNReal.iSup fun n =>
        (bindContext (Hom.comp (prefixSum d n) input) kernel w).val A := by
    funext w
    simp only [bindContext_apply]
    exact extend_continuous d (input w) (Space.curry kernel w) @hA
  have measurable : ∀ n, ENNRealMeasurable W.toMeasurable
      (fun w => (bindContext (Hom.comp (prefixSum d n) input) kernel w).val A) := fun n =>
    ENNRealMeasurable.comp (evaluation_measurable Z @hA)
      (bindContext (Hom.comp (prefixSum d n) input) kernel).toMeasurable
  have monotone : ∀ n w,
      ENNReal.le ((bindContext (Hom.comp (prefixSum d n) input) kernel w).val A)
        ((bindContext (Hom.comp (prefixSum d (n + 1)) input) kernel w).val A) := by
    intro n w
    rw [bindContext_apply, bindContext_apply]
    change ENNReal.le ((bind (prefixSum d n (input w)) (Space.curry kernel w)).val A)
      ((bind (prefixSum d (n + 1) (input w)) (Space.curry kernel w)).val A)
    rw [bind_val, bind_val, Measure.bind_apply _ _ @hA, Measure.bind_apply _ _ @hA,
      prefix_lintegral, prefix_lintegral]
    exact ENNReal.partialSum_step _ n
  rw [bind_val, Measure.bind_apply _ _ @hA]
  change lintegral law.val (fun w => (bindContext (Hom.comp (sum d) input) kernel w).val A) = _
  rw [pointwise, lintegral_iSup law.val _ measurable monotone]
  apply congrArg ENNReal.iSup
  funext n
  rw [bind_val, Measure.bind_apply _ _ @hA]
  rfl

end

end Probability.QuasiBorel.SFinite
