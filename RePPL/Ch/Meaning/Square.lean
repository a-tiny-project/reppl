module

public import RePPL.Ch.Meaning.FirstOrder.Fold
public import Probability.QuasiBorel.SFinite.Iteration.Transfer
public import Probability.QuasiBorel.SFinite.Weighting
public import Probability.QuasiBorel.SFinite.Sequence
public import RePPL.Ch.Meaning.Space.Tensor

@[expose] public section

set_option autoImplicit false

/-! # Commuting squares of s-finite kernels

`Commutes entry source target exit state` says that the Kleisli square
`source ∘ entry = exit ∘ target` commutes at `state`: running `source` on what
`entry` draws is running `target` and reading back through `exit`. It is one
equation of s-finite laws, and nothing in it names a program construct, a
family or a model.

The operations on squares are facts about `SFinite.bind`:
- pasting (`Commutes.seq`), associativity of `bind` guarded by where the first
  target concentrates;
- iteration over a list (`Commutes.foldM_guarded`, `Commutes.foldM_valid`),
  pasting by induction on the prefix;
- postcomposition of source and exit by one kernel (`Commutes.map`);
- least fixed points (`Commutes.fix`): squares that hold at the unfoldings of
  two positive maps whenever they held one depth earlier hold at the least
  fixed points. Zero commutes with zero, and binding before or after a
  represented cumulative chain is continuous, so no admissibility premise is
  left. Termination is not part of it: `fix f => f` has the zero law on both
  sides;
- finite products (`Commutes.product`): squares at one state, one per index of
  `Fin n`, give the square between the independent products of their entries
  and targets, with one kernel per coordinate as source and exit
  (`coordinatewise`). The conclusion is joint: the coordinates are drawn
  independently on both sides, so correct marginals alone do not give it.
  `Commutes.shape` is the same over the indices of a shape, where the
  product nests one finite product per extent (`RePPL.Ch.Meaning.Space.Tensor.Laws.product`);
- an independent draw moved past the target (`Commutes.independent`) and a
  factor neither side reads kept beside both (`Commutes.frame`), both
  s-finite bind commutation.

A square whose exit is the weighted lane is read on tests
(`bind_weightedLane_iff`): its source law integrates each measurable test as
the target law integrates the test weighed by the lane's weight. Over a
shape, the weighted lanes run index by index are one weighted point: the table
of values, weighed by the product of the lanes' weights in enumeration order
(`shapewise_weightedLane`).

Marginalization reads a square with a latent family as entry. A weighted
sampler at the law is the square with the encoding as entry, the target's law
as source, the sampler as target and the weighted lane as exit.
-/

namespace RePPL.Ch.Meaning.Square

open Probability Probability.QuasiBorel

variable {S X Y T Y' T' W : Space.{0, 0} SFinite.realSource}

/-- A stretch is marginalized at a state: the source run on the latent drawn
from the entry family is the target run read back through the exit family. -/
def Commutes (entry : Hom S (SFinite.object X)) (source : Hom X (SFinite.object Y))
    (target : Hom S (SFinite.object T)) (exit : Hom T (SFinite.object Y)) (state : S.Carrier) :
    Prop :=
  SFinite.bind (entry state) source = SFinite.bind (target state) exit

/-- **Sequencing.** A stretch marginalized at a state, whose target leaves
only valid middle states almost surely, followed by one marginalized at every
valid middle state with the first one's exit family as entry, is marginalized:
the squares paste. At `valid := fun _ => True` the second square is asked at
every middle state. -/
theorem Commutes.seq {entry : Hom S (SFinite.object X)} {source : Hom X (SFinite.object Y)}
    {target : Hom S (SFinite.object T)} {exit : Hom T (SFinite.object Y)}
    {next : Hom Y (SFinite.object Y')} {target' : Hom T (SFinite.object T')}
    {exit' : Hom T' (SFinite.object Y')} {state : S.Carrier} (valid : T.Carrier → Prop)
    (first : Commutes entry source target exit state)
    (keeps : SFinite.Concentrated (target state) valid)
    (second : ∀ middle, valid middle → Commutes exit next target' exit' middle) :
    Commutes entry (Hom.comp (SFinite.extend next) source)
      (Hom.comp (SFinite.extend target') target) exit' state := by
  unfold Commutes at first second ⊢
  show SFinite.bind (entry state) (Hom.comp (SFinite.extend next) source) =
    SFinite.bind (SFinite.bind (target state) target') exit'
  rw [← SFinite.bind_assoc, first, SFinite.bind_assoc, SFinite.bind_assoc]
  exact keeps _ _ fun middle holds => second middle holds

/-- **The fold, guarded on its prefix.** Squares from each prefix's family to
the next, asked only where the list holds the row and at `Good` of the prefix
and the rest, fold to the list's square from the empty prefix's family to the
whole list's, and the fold of targets keeps `Good` of the whole list. The
s-finite form of `Probability.Measure.Kernel.KernelCommutes.fold_guarded`.
`Commutes.foldM_valid` and `Marginal.foldM` are its instances at a constant
family with `Good` the invariant. -/
theorem Commutes.foldM_guarded {α : Type} {family : List α → Hom S (SFinite.object X)}
    {step : α → Hom X (SFinite.object X)} {target : α → Hom S (SFinite.object S)}
    {Good : List α → List α → S.Carrier → Prop}
    (rows : List α)
    (square : ∀ visited y remaining point, rows = visited ++ y :: remaining →
      Good visited (y :: remaining) point →
      Commutes (family visited) (step y) (target y) (family (visited ++ [y])) point)
    (keeps : ∀ visited y remaining point, rows = visited ++ y :: remaining →
      Good visited (y :: remaining) point →
      SFinite.Concentrated (target y point) (Good (visited ++ [y]) remaining)) :
    ∀ remaining visited point, rows = visited ++ remaining → Good visited remaining point →
      Commutes (family visited) (FirstOrder.Fold.kernel step remaining)
          (FirstOrder.Fold.kernel target remaining) (family rows) point ∧
        SFinite.Concentrated (FirstOrder.Fold.kernel target remaining point) (Good rows [])
  | [], visited, point, path, good => by
      rw [List.append_nil] at path
      subst path
      refine ⟨?_, ?_⟩
      · unfold Commutes
        rw [FirstOrder.Fold.kernel_nil_apply, SFinite.pure_bind]
        exact SFinite.bind_unit _
      · rw [FirstOrder.Fold.kernel_nil_apply]
        exact SFinite.concentrated_pure point good
  | y :: remaining, visited, point, path, good => by
      have longer : rows = (visited ++ [y]) ++ remaining := by
        rw [path, List.append_assoc, List.singleton_append]
      have later := fun middle (valid : Good (visited ++ [y]) remaining middle) =>
        Commutes.foldM_guarded rows square keeps remaining (visited ++ [y]) middle longer valid
      refine ⟨Commutes.seq (Good (visited ++ [y]) remaining)
        (square visited y remaining point path good) (keeps visited y remaining point path good)
        fun middle valid => (later middle valid).1, ?_⟩
      rw [FirstOrder.Fold.kernel_cons_apply]
      refine SFinite.concentrated_bind_on _ _
        (SFinite.concentrated_mono (keeps visited y remaining point path good) ?_)
      exact fun middle valid => (later middle valid).2

/-- **The fold under an invariant.** The steps need be marginalized only at
valid statistics, when each target step from a valid statistic leaves valid
ones almost surely. This is `Commutes.foldM_guarded` at the constant family
with `Good` the invariant; at the trivial invariant it is the plain fold. -/
theorem Commutes.foldM_valid {α : Type} {family : Hom S (SFinite.object X)}
    {step : α → Hom X (SFinite.object X)} {target : α → Hom S (SFinite.object S)}
    (valid : S.Carrier → Prop)
    (each : ∀ y state, valid state → Commutes family (step y) (target y) family state)
    (keeps : ∀ y state, valid state → SFinite.Concentrated (target y state) valid) :
    ∀ (ys : List α) (state : S.Carrier), valid state →
      Commutes family (FirstOrder.Fold.kernel step ys) (FirstOrder.Fold.kernel target ys) family
        state :=
  fun ys state holds =>
    (Commutes.foldM_guarded (family := fun _ => family) (Good := fun _ _ => valid) ys
      (fun _ y _ point _ good => each y point good) (fun _ y _ point _ good => keeps y point good)
      ys [] state rfl holds).1

/-- Concentration is monotone in the predicate. -/
theorem concentrated_mono {law : SFinite.Law S} {small large : S.Carrier → Prop}
    (most : SFinite.Concentrated law small) (grows : ∀ point, small point → large point) :
    SFinite.Concentrated law large :=
  SFinite.concentrated_mono most grows

/-- **Restriction.** A marginalized stretch stays marginalized when the source
and the exit are both followed by one kernel: a projection that drops a
component of what the rest reads, or any later stretch that reads only that. -/
theorem Commutes.map {entry : Hom S (SFinite.object X)} {source : Hom X (SFinite.object Y)}
    {target : Hom S (SFinite.object T)} {exit : Hom T (SFinite.object Y)} {state : S.Carrier}
    (after : Hom Y (SFinite.object Y')) (square : Commutes entry source target exit state) :
    Commutes entry (Hom.comp (SFinite.extend after) source) target
      (Hom.comp (SFinite.extend after) exit) state := by
  unfold Commutes at square ⊢
  rw [← SFinite.bind_assoc, square, SFinite.bind_assoc]

/-- Binding a law before the limit of a represented cumulative chain is the
supremum of binding it before the prefixes, by monotone convergence. -/
theorem bind_sum_continuous (law : SFinite.Law X) (d : Nat → SFinite.FamilyHom X Y)
    {A : Probability.Measure.Set Y.Carrier} (hA : Y.toMeasurable.Measurable A) :
    (SFinite.bind law (SFinite.sum d)).val A =
      Probability.Real.ENNReal.iSup fun n => (SFinite.bind law (SFinite.prefixSum d n)).val A := by
  have reading : ∀ f : SFinite.FamilyHom X Y, SFinite.bind law f =
      SFinite.bind law (SFinite.bindContext (Hom.comp f (Hom.identity X))
        (Hom.comp (SFinite.unit Y) (Space.second X Y))) := fun f =>
    SFinite.bind_congr rfl fun x => by
      rw [SFinite.bindContext_apply]
      exact (SFinite.bind_unit (f x)).symm
  rw [reading (SFinite.sum d)]
  exact (SFinite.mixture_continuous law (Hom.identity X) _ d @hA).trans
    (congrArg Probability.Real.ENNReal.iSup (funext fun n =>
      congrArg (fun l : SFinite.Law Y => l.val A) (reading (SFinite.prefixSum d n)).symm))

/-- The weighted lane read on a measurable test: binding a law of lanes
through it integrates the test as the law integrates the test weighed by each
lane's weight. -/
theorem lintegral_bind_weightedLane (sampler : SFinite.Law (SFinite.Lane Y))
    {t : Y.Carrier → Real.ENNReal} (measurable : Measure.ENNRealMeasurable Y.toMeasurable t) :
    Measure.lintegral (SFinite.bind sampler (SFinite.weightedLane Y)).val t =
      Measure.lintegral sampler.val
        (fun lane => Real.ENNReal.mul (Real.ENNReal.finite lane.2) (t lane.1)) := by
  rw [SFinite.bind_val, Measure.Measure.lintegral_bind _ _ measurable]
  exact Measure.lintegral_congr _ fun lane =>
    SFinite.lintegral_weightedLane (SFinite.measurableTest measurable) lane

/-- A law is a law of lanes read through the weighted lane exactly when each
measurable test integrates against it as the test weighed by the lane's weight
integrates against the lanes. -/
theorem bind_weightedLane_iff (target : SFinite.Law Y) (sampler : SFinite.Law (SFinite.Lane Y)) :
    target = SFinite.bind sampler (SFinite.weightedLane Y) ↔
      ∀ t, Measure.ENNRealMeasurable Y.toMeasurable t →
        Measure.lintegral target.val t = Measure.lintegral sampler.val
          (fun lane => Real.ENNReal.mul (Real.ENNReal.finite lane.2) (t lane.1)) := by
  refine ⟨fun equal t measurable => equal ▸ lintegral_bind_weightedLane sampler measurable,
    fun weighs => ?_⟩
  apply SFinite.Law.ext
  apply Measure.Measure.ext
  intro A hA
  have indicator : Measure.ENNRealMeasurable Y.toMeasurable
      (Measure.ennrealIndicator A fun _ => Real.ENNReal.one) :=
    Measure.ENNRealMeasurable.indicator @hA (Measure.ENNRealMeasurable.constant _ _)
  rw [Measure.apply_eq_lintegral_indicator _ @hA, Measure.apply_eq_lintegral_indicator _ @hA,
    lintegral_bind_weightedLane sampler indicator]
  exact weighs _ indicator

/-- **Least fixed points.** Two positive maps whose unfoldings keep the square
at every valid state, one depth from the last, keep it at their least fixed
points. The empty families commute, and both sides of the square preserve
limits of represented cumulative chains, so the induction needs only the
step. -/
theorem Commutes.fix {entry : Hom S (SFinite.object X)} {exit : Hom T (SFinite.object Y)}
    (source : SFinite.PositiveMap X Y X Y) (target : SFinite.PositiveMap S T S T)
    (valid : S.Carrier → Prop)
    (step : ∀ n, (∀ state, valid state →
        Commutes entry (SFinite.unroll source n) (SFinite.unroll target n) exit state) →
      ∀ state, valid state → Commutes entry (source.operator (SFinite.unroll source n))
        (target.operator (SFinite.unroll target n)) exit state) :
    ∀ state, valid state →
      Commutes entry (SFinite.least source) (SFinite.least target) exit state := by
  have equal := SFinite.least_equalize_step source target
    (ι := Subtype valid) (Z := Y)
    (fun f i => SFinite.bind (entry i.1) f) (fun g i => SFinite.bind (g i.1) exit)
    (funext fun _ => (SFinite.bind_zero _).trans (SFinite.zero_bind exit).symm)
    (fun n unfolded => funext fun i =>
      step n (fun state holds => congrFun unfolded ⟨state, holds⟩) i.1 i.2)
    (fun d i _ hA => bind_sum_continuous (entry i.1) d @hA)
    (fun e i _ hA => SFinite.extend_continuous e i.1 exit @hA)
  exact fun state holds => congrFun equal ⟨state, holds⟩

/-- One kernel per coordinate of a tuple, run independently. -/
noncomputable def coordinatewise {n : Nat} (kernels : Fin n → Hom X (SFinite.object Y)) :
    Hom (Space.pi fun _ : Fin n => X) (SFinite.object (Space.pi fun _ : Fin n => Y)) :=
  SFinite.sequence n fun index => Hom.comp (kernels index) (Space.project _ index)

/-- The independent product of binds is the bind of the independent product
through the kernels run coordinate by coordinate. -/
theorem sequence_bind : ∀ (n : Nat) (family : Fin n → Hom S (SFinite.object X))
    (kernels : Fin n → Hom X (SFinite.object Y)) (state : S.Carrier),
    SFinite.sequence n (fun index => Hom.comp (SFinite.extend (kernels index)) (family index))
        state =
      SFinite.bind (SFinite.sequence n family state) (coordinatewise kernels)
  | 0, _, kernels, _ => by
      rw [SFinite.sequence_zero, SFinite.sequence_zero]
      exact (SFinite.pure_bind (show (Space.pi fun _ : Fin 0 => X).Carrier from
        fun index => index.elim0) (coordinatewise kernels)).symm
  | n + 1, family, kernels, state => by
      rw [SFinite.sequence_succ, SFinite.sequence_succ]
      have rest := sequence_bind n (fun index => family index.succ)
        (fun index => kernels index.succ) state
      have first : Hom.comp (SFinite.extend (kernels 0)) (family 0) state =
          SFinite.bind (family 0 state) (kernels 0) := rfl
      rw [first, rest, SFinite.product_bind_pair, SFinite.map_bind, SFinite.bind_map]
      refine congrArg (SFinite.bind _) (Hom.ext fun pair => ?_)
      show SFinite.map (SFinite.cons Y n)
          (SFinite.product Y (Space.pi fun _ : Fin n => Y)
            (kernels 0 pair.1, coordinatewise (fun index => kernels index.succ) pair.2)) =
        SFinite.map (SFinite.cons Y n)
          (SFinite.product Y (Space.pi fun _ : Fin n => Y)
            (kernels 0 pair.1, SFinite.sequence n (fun index =>
              Hom.comp (kernels index.succ) (Space.project _ index.succ))
                (SFinite.cons X n pair)))
      exact congrArg (fun law => SFinite.map (SFinite.cons Y n)
        (SFinite.product Y (Space.pi fun _ : Fin n => Y) (kernels 0 pair.1, law)))
        (SFinite.sequence_congr_at n _ _ fun _ => rfl)

/-- **Finite products.** Squares at one state, one per index, give the square
between the independent products of the entries and of the targets, with the
sources and the exits run coordinate by coordinate. -/
theorem Commutes.product {n : Nat} {entry : Fin n → Hom S (SFinite.object X)}
    {source : Fin n → Hom X (SFinite.object Y)} {target : Fin n → Hom S (SFinite.object T)}
    {exit : Fin n → Hom T (SFinite.object Y)} {state : S.Carrier}
    (squares : ∀ index, Commutes (entry index) (source index) (target index) (exit index) state) :
    Commutes (SFinite.sequence n entry) (coordinatewise source) (SFinite.sequence n target)
      (coordinatewise exit) state := by
  unfold Commutes
  rw [← sequence_bind, ← sequence_bind]
  exact SFinite.sequence_congr_at n _ _ squares

/-- One kernel per index of a shape, run independently on a table over its
indices. -/
noncomputable def shapewise (shape : Syntax.Type.Shape)
    (kernels : Syntax.Type.Shape.Index shape → Hom X (SFinite.object Y)) :
    Hom (Space.pi fun _ : Syntax.Type.Shape.Index shape => X)
      (SFinite.object (Space.pi fun _ : Syntax.Type.Shape.Index shape => Y)) :=
  RePPL.Ch.Meaning.Space.Tensor.Laws.product .sfin shape fun index =>
    Hom.comp (kernels index) (Space.project _ index)

/-- The product over a shape of binds is the bind of the product through the
kernels run index by index. -/
theorem product_bind_shape (shape : Syntax.Type.Shape)
    (family : Syntax.Type.Shape.Index shape → Hom S (SFinite.object X))
    (kernels : Syntax.Type.Shape.Index shape → Hom X (SFinite.object Y)) (state : S.Carrier) :
    RePPL.Ch.Meaning.Space.Tensor.Laws.product .sfin shape
        (fun index => Hom.comp (SFinite.extend (kernels index)) (family index)) state =
      SFinite.bind (RePPL.Ch.Meaning.Space.Tensor.Laws.product .sfin shape family state) (shapewise shape kernels) := by
  rw [RePPL.Ch.Meaning.Space.Tensor.Laws.product_flat, RePPL.Ch.Meaning.Space.Tensor.Laws.product_flat]
  change SFinite.map (RePPL.Ch.Meaning.Space.Tensor.Laws.readPositions shape Y)
      (SFinite.sequence (RePPL.Ch.Syntax.Type.Shape.size shape)
        (fun place => Hom.comp (SFinite.extend (kernels (RePPL.Ch.Syntax.Type.Shape.unposition shape place)))
          (family (RePPL.Ch.Syntax.Type.Shape.unposition shape place))) state) =
    SFinite.bind (SFinite.map (RePPL.Ch.Meaning.Space.Tensor.Laws.readPositions shape X)
      (SFinite.sequence (RePPL.Ch.Syntax.Type.Shape.size shape)
        (fun place => family (RePPL.Ch.Syntax.Type.Shape.unposition shape place)) state)) (shapewise shape kernels)
  rw [sequence_bind, SFinite.map_bind, SFinite.bind_map]
  refine congrArg (SFinite.bind _) (Hom.ext fun table => ?_)
  change SFinite.map (RePPL.Ch.Meaning.Space.Tensor.Laws.readPositions shape Y)
      (SFinite.sequence (RePPL.Ch.Syntax.Type.Shape.size shape)
        (fun place => Hom.comp (kernels (RePPL.Ch.Syntax.Type.Shape.unposition shape place))
          (Space.project _ place)) table) =
    RePPL.Ch.Meaning.Space.Tensor.Laws.product .sfin shape
      (fun index => Hom.comp (kernels index) (Space.project _ index))
      (RePPL.Ch.Meaning.Space.Tensor.Laws.readPositions shape X table)
  rw [RePPL.Ch.Meaning.Space.Tensor.Laws.product_flat]
  exact congrArg (SFinite.map (RePPL.Ch.Meaning.Space.Tensor.Laws.readPositions shape Y))
    (SFinite.sequence_congr_at (RePPL.Ch.Syntax.Type.Shape.size shape) _ _ fun place => by
      show (kernels (RePPL.Ch.Syntax.Type.Shape.unposition shape place)) (table place) =
        (kernels (RePPL.Ch.Syntax.Type.Shape.unposition shape place))
          (table (RePPL.Ch.Syntax.Type.Shape.position shape (RePPL.Ch.Syntax.Type.Shape.unposition shape place)))
      rw [RePPL.Ch.Syntax.Type.Shape.position_unposition])

/-- **Products over a shape.** Squares at one state, one per index of a shape,
give the square between the products over the shape of the entries and of the
targets, with the sources and the exits run index by index. -/
theorem Commutes.shape (shape : Syntax.Type.Shape)
    {entry : Syntax.Type.Shape.Index shape → Hom S (SFinite.object X)}
    {source : Syntax.Type.Shape.Index shape → Hom X (SFinite.object Y)}
    {target : Syntax.Type.Shape.Index shape → Hom S (SFinite.object T)}
    {exit : Syntax.Type.Shape.Index shape → Hom T (SFinite.object Y)} {state : S.Carrier}
    (squares : ∀ index, Commutes (entry index) (source index) (target index) (exit index) state) :
    Commutes (RePPL.Ch.Meaning.Space.Tensor.Laws.product .sfin shape entry) (shapewise shape source)
      (RePPL.Ch.Meaning.Space.Tensor.Laws.product .sfin shape target) (shapewise shape exit) state := by
  unfold Commutes
  rw [← product_bind_shape, ← product_bind_shape]
  exact RePPL.Ch.Meaning.Space.Tensor.Laws.product_congr_at .sfin shape _ _ squares

/-- A weighted point is the scaled point mass. -/
theorem weightedPoint_scale (weight : Real.ENNReal) (point : X.Carrier) :
    SFinite.weightedPoint X (weight, point) = SFinite.scale X (weight, SFinite.pure X point) :=
  rfl

/-- A weighted lane is the weighted point at its value. -/
theorem weightedLane_point (lane : (SFinite.Lane X).Carrier) :
    SFinite.weightedLane X lane =
      SFinite.weightedPoint X (Real.ENNReal.finite lane.2, lane.1) :=
  rfl

/-- Weighted lanes read at one point and run index by index over a shape are
one weighted point: the table of values, weighed by the product of the lanes'
weights in enumeration order. -/
theorem product_weightedLane (shape : Syntax.Type.Shape)
    (read : Syntax.Type.Shape.Index shape → Hom S (SFinite.Lane Y)) (state : S.Carrier) :
    RePPL.Ch.Meaning.Space.Tensor.Laws.product .sfin shape
        (fun index => Hom.comp (SFinite.weightedLane Y) (read index)) state =
      SFinite.weightedPoint (Space.pi fun _ : Syntax.Type.Shape.Index shape => Y)
        (Syntax.Type.Shape.fold Real.ENNReal.mul Real.ENNReal.one
          (fun index => Real.ENNReal.finite (read index state).2),
          fun index => (read index state).1) := by
  rw [RePPL.Ch.Meaning.Space.Tensor.Laws.product_scale shape _
      (fun index => Hom.comp (SFinite.unit Y)
        (Hom.comp (Space.first Y SFinite.finiteWeightSpace) (read index)))
      (fun index => Real.ENNReal.finite (read index state).2) state
      fun index => weightedLane_point (read index state),
    RePPL.Ch.Meaning.Space.Tensor.Laws.product_pure]
  exact (weightedPoint_scale _ _).symm

/-- Weighted lanes run index by index over a shape are one weighted point. -/
theorem shapewise_weightedLane (shape : Syntax.Type.Shape)
    (table : (Space.pi fun _ : Syntax.Type.Shape.Index shape => SFinite.Lane Y).Carrier) :
    shapewise shape (fun _ => SFinite.weightedLane Y) table =
      SFinite.weightedPoint (Space.pi fun _ : Syntax.Type.Shape.Index shape => Y)
        (Syntax.Type.Shape.fold Real.ENNReal.mul Real.ENNReal.one
          (fun index => Real.ENNReal.finite (table index).2), fun index => (table index).1) :=
  product_weightedLane shape (fun index => Space.project _ index) table

/-- **A stretch that reads no view.** A source that draws from a law not reading
the latent and continues on both commutes with the target that draws the same
law beside the state, read back through the exit that draws the latent
afterwards. This is `SFinite.bind_comm`. -/
theorem Commutes.independent {A : Space.{0, 0} SFinite.realSource}
    {entry : Hom S (SFinite.object X)} (second : SFinite.Law A)
    (family : Hom (Space.product X A) (SFinite.object Y))
    {target : Hom S (SFinite.object (Space.product S A))}
    {exit : Hom (Space.product S A) (SFinite.object Y)} {state : S.Carrier}
    (targetAt : target state =
      SFinite.bindContext (Hom.constant S (SFinite.object A) second) (SFinite.unit _) state)
    (exitAt : ∀ value, exit (state, value) =
      SFinite.bind (entry state) (Space.curry (Hom.comp family (Space.swap A X)) value)) :
    Commutes entry (SFinite.bindContext (Hom.constant X (SFinite.object A) second) family)
      target exit state := by
  unfold Commutes
  rw [SFinite.bind_comm, targetAt, SFinite.bindContext_apply, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun value => ?_
  rw [SFinite.bindContext_apply]
  show _ = SFinite.bind (SFinite.pure _ (state, value)) exit
  rw [SFinite.pure_bind, exitAt]
  rfl

/-- The point `w` kept beside a value. -/
noncomputable def keepAt (w : W.Carrier) : Hom Y (SFinite.object (Space.product W Y)) :=
  Hom.comp (SFinite.unit _) (Space.pair (Hom.constant Y W w) (Hom.identity Y))

/-- A kernel run beside a factor it does not read: `(w, x) ↦ map (w, ·) (kernel x)`. -/
noncomputable def besideLaw (kernel : Hom X (SFinite.object Y)) :
    Hom (Space.product W X) (SFinite.object (Space.product W Y)) :=
  SFinite.bindContext (Hom.comp kernel (Space.second W X))
    (Hom.comp (SFinite.unit _)
      (Space.pair (Hom.comp (Space.first W X) (Space.first _ _)) (Space.second _ _)))

theorem besideLaw_apply (kernel : Hom X (SFinite.object Y)) (w : W.Carrier) (x : X.Carrier) :
    besideLaw kernel (w, x) = SFinite.bind (kernel x) (keepAt w) :=
  (SFinite.bindContext_apply _ _ _).trans (SFinite.bind_congr rfl fun _ => rfl)

/-- **The frame.** A square commutes beside an independent factor that
neither side reads: `w ← rest; x ← entry; y ← source x; (w, y)` is
`t ← target; w ← rest; y ← exit t; (w, y)`. -/
theorem Commutes.frame {entry : Hom S (SFinite.object X)} {source : Hom X (SFinite.object Y)}
    {target : Hom S (SFinite.object T)} {exit : Hom T (SFinite.object Y)} {state : S.Carrier}
    (rest : SFinite.Law W) (square : Commutes entry source target exit state) :
    SFinite.bind rest
        (SFinite.bindContext (Hom.constant W (SFinite.object X) (entry state)) (besideLaw source)) =
      SFinite.bind (target state)
        (SFinite.bindContext (Hom.constant T (SFinite.object W) rest)
          (Hom.comp (besideLaw exit) (Space.swap T W))) := by
  have commutes : SFinite.bind (entry state) source = SFinite.bind (target state) exit := square
  have inner : ∀ w : W.Carrier,
      SFinite.bindContext (Hom.constant W (SFinite.object X) (entry state)) (besideLaw source) w =
        SFinite.bindContext (Hom.constant W (SFinite.object T) (target state))
          (besideLaw exit) w := by
    intro w
    rw [SFinite.bindContext_apply, SFinite.bindContext_apply]
    calc SFinite.bind (entry state) (Space.curry (besideLaw source) w)
        = SFinite.bind (entry state) (Hom.comp (SFinite.extend (keepAt w)) source) :=
          SFinite.bind_congr rfl fun x => besideLaw_apply source w x
      _ = SFinite.bind (SFinite.bind (entry state) source) (keepAt w) :=
          (SFinite.bind_assoc _ _ _).symm
      _ = SFinite.bind (SFinite.bind (target state) exit) (keepAt w) :=
          congrArg (fun law => SFinite.bind law (keepAt w)) commutes
      _ = SFinite.bind (target state) (Hom.comp (SFinite.extend (keepAt w)) exit) :=
          SFinite.bind_assoc _ _ _
      _ = SFinite.bind (target state) (Space.curry (besideLaw exit) w) :=
          SFinite.bind_congr rfl fun t => (besideLaw_apply exit w t).symm
  exact (SFinite.bind_congr rfl inner).trans (SFinite.bind_comm _ _ _)

end RePPL.Ch.Meaning.Square
