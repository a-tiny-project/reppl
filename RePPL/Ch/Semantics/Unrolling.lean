import RePPL.Ch.Semantics.Substitution
import RePPL.Ch.Semantics.Conditioning
import RePPL.Ch.TypeNotation
import Problib.Measure.Kernel.Site.Scan
import Problib.Measure.Kernel.Composition.Bind.Transport
import Problib.Measure.Kernel.Product.Transport
import Trust.Claim

/-! # Unrolling a `vmap` into its chain of binds

`vmap values body` runs `body` once per lane of a static shape, each lane at
its entry of `values`, and no lane reads another. So it is a chain: start from
a tensor, and at each lane, in enumeration order, run the body at the lane's
entry and write the draw into that lane. `unroll values body initial` is the
chain as Church code, and `unroll_kernel` proves that it has the `vmap`'s
kernel whatever tensor it starts from, because every lane is written once.

The proof reads the chain through Problib's site refresh. Writing a draw into a
lane is `Site.replace`, so a lane step at a fixed environment is a site update
whose kernel ignores the table, and the chain is `Site.refresh` over the
enumeration (`unrollFromInterpretation_apply`). `refresh_enumerate` proves that
this refresh is the shaped product that defines the `vmap`'s kernel. Refreshing
the sites of a smaller index, embedded in a larger table, is the smaller refresh
pushed forward by the embedding (`refresh_map_embedding`), and the shaped
product folds its extents in the same order the enumeration lists them.

`laneAt` reads a body's argument at a lane of `values`. The chain reads it at a
literal lane, and a tabulated reduction over the lanes reads it at the bound
index, which is how the lanewise rules in `RePPL/Ag/Lanewise` deliver their
products.

At grade `.sfin` the unrolled program is `Templates.chain` over the
enumeration, so a plate of static shape is a chain of fixed length.
-/

set_option autoImplicit false

namespace RePPL.Ch.Semantics

open Problib.Measure Problib.Measure.Real Problib.Real

/-! ### Refreshing every site is the product -/

section Refresh

variable {result : Type} {target : Space result}

/-- Refreshing the image sites of a smaller index, inside a larger table, is
the smaller refresh pushed forward by the embedding. `equivariant` says the
embedding writes a site of the smaller index into its image site. -/
theorem refresh_map_embedding {lanes sites : Type} [DecidableEq lanes] [DecidableEq sites]
    (embedSite : lanes → sites) (embed : (lanes → result) → sites → result)
    (embedMeasurable : MeasurableMap (Space.pi fun _ : lanes => target)
      (Space.pi fun _ : sites => target) embed)
    (equivariant : ∀ (table : lanes → result) (lane : lanes) (value : result),
      embed (Kernel.Site.replace table lane value) =
        Kernel.Site.replace (embed table) (embedSite lane) value)
    (reference : sites → Measure target)
    (referenceFinite : ∀ site, Measure.SFinite (reference site)) :
    (order : List lanes) → (table : lanes → result) →
      Kernel.Site.refresh (spaces := fun _ : sites => target) (order.map embedSite) reference
          referenceFinite (embed table) =
        (Kernel.Site.refresh (spaces := fun _ : lanes => target) order
          (fun lane => reference (embedSite lane)) (fun lane => referenceFinite (embedSite lane))
          table).map embed embedMeasurable
  | [], table => by
      show Measure.dirac _ (embed table) = (Measure.dirac _ table).map embed embedMeasurable
      exact (Measure.map_dirac embed embedMeasurable table).symm
  | lane :: order, table => by
      rw [List.map_cons, Kernel.Site.refresh_cons, Kernel.Site.refresh_cons, Kernel.comp_apply,
        Kernel.comp_apply, Kernel.Site.Step.const_run_apply, Kernel.Site.Step.const_run_apply,
        Measure.bind_map, Measure.bind_map, Measure.map_bind]
      apply congrArg (Measure.bind (reference (embedSite lane)))
      apply Kernel.ext
      intro value
      rw [Kernel.precomp_apply, Kernel.map_apply, Kernel.precomp_apply, ← equivariant]
      exact refresh_map_embedding embedSite embed embedMeasurable equivariant reference
        referenceFinite order (Kernel.Site.replace table lane value)

/-- Refreshing every coordinate of an extent, from the factors of a finite
product at one input, is that product at the input, from any table. -/
theorem refresh_finRange {carrier : Type} {source : Space carrier} {grade : Grade} :
    (extent : Nat) → (family : Fin extent → GradedKernel source target grade) →
      (input : carrier) →
      (finite : ∀ coordinate, Measure.SFinite ((family coordinate).kernel input)) →
      (table : Fin extent → result) →
      Kernel.Site.refresh (spaces := fun _ : Fin extent => target) (List.finRange extent)
          (fun coordinate => (family coordinate).kernel input) finite table =
        (GradedKernel.finProduct extent family).kernel input
  | 0, family, input, finite, table => by
      rw [List.finRange_zero]
      show Measure.dirac _ table = Measure.dirac _ (fun coordinate : Fin 0 => coordinate.elim0)
      exact congrArg (Measure.dirac _) (funext fun coordinate => coordinate.elim0)
  | extent + 1, family, input, finite, table => by
      rw [List.finRange_succ, Kernel.Site.refresh_cons, Kernel.comp_apply,
        Kernel.Site.Step.const_run_apply, Measure.bind_map]
      change _ = ((((family 0).pair (GradedKernel.finProduct extent fun coordinate =>
        family coordinate.succ)).kernel input).map _ (GradedKernel.cons_measurable target extent))
      rw [GradedKernel.pair_apply, Measure.prod, Measure.semiproduct, Measure.map_bind]
      apply congrArg (Measure.bind ((family 0).kernel input))
      apply Kernel.ext
      intro value
      rw [Kernel.precomp_apply, Kernel.map_apply, Kernel.attach_apply, Kernel.const_apply,
        Measure.map_comp]
      have separated : Kernel.Site.replace table 0 value =
          Fin.cases (motive := fun _ => result) value fun coordinate => table coordinate.succ := by
        funext coordinate
        induction coordinate using Fin.cases with
        | zero => exact Kernel.Site.replace_same table 0 value
        | succ coordinate =>
            exact Kernel.Site.replace_of_ne table value (Fin.succ_ne_zero coordinate)
      have equivariant : ∀ (rest : Fin extent → result) (coordinate : Fin extent) (entry : result),
          Fin.cases (motive := fun _ => result) value (Kernel.Site.replace rest coordinate entry) =
            Kernel.Site.replace (Fin.cases (motive := fun _ => result) value rest)
              coordinate.succ entry := by
        intro rest coordinate entry
        funext position
        induction position using Fin.cases with
        | zero =>
            exact (Kernel.Site.replace_of_ne (Fin.cases (motive := fun _ => result) value rest)
              entry (Fin.succ_ne_zero coordinate).symm).symm
        | succ position =>
            by_cases same : position = coordinate
            · subst same
              exact (Kernel.Site.replace_same rest position entry).trans
                (Kernel.Site.replace_same (Fin.cases (motive := fun _ => result) value rest)
                  position.succ entry).symm
            · exact (Kernel.Site.replace_of_ne rest entry same).trans
                (Kernel.Site.replace_of_ne (Fin.cases (motive := fun _ => result) value rest)
                  entry (fun equal : position.succ = coordinate.succ =>
                    same (Fin.succ_inj.mp equal))).symm
      have embedMeasurable : MeasurableMap (Space.pi fun _ : Fin extent => target)
          (Space.pi fun _ : Fin (extent + 1) => target)
          (fun rest => Fin.cases (motive := fun _ => result) value rest) :=
        MeasurableMap.comp (GradedKernel.cons_measurable target extent)
          (Kernel.pair_left_measurable (source := target)
            (target := Space.pi fun _ : Fin extent => target) value)
      rw [separated, refresh_map_embedding Fin.succ
          (fun rest => Fin.cases (motive := fun _ => result) value rest) embedMeasurable
          equivariant (fun coordinate => (family coordinate).kernel input) finite
          (List.finRange extent) (fun coordinate => table coordinate.succ),
        refresh_finRange extent (fun coordinate => family coordinate.succ) input
          (fun coordinate => finite coordinate.succ) (fun coordinate => table coordinate.succ)]
        <;> rfl

/-- Reading a table of rows as a table of the joined shape is measurable. -/
private theorem rows_measurable (extent : Nat) (rest : Shape) :
    MeasurableMap (Space.pi fun _ : Fin extent => Space.pi fun _ : Shape.Index rest => target)
      (Space.pi fun _ : Shape.Index (extent :: rest) => target)
      (fun (rows : Fin extent → Shape.Index rest → result)
        (index : Fin extent × Shape.Index rest) => rows index.1 index.2) :=
  Space.pi_measurable fun index : Fin extent × Shape.Index rest =>
    MeasurableMap.comp (Space.coordinate_measurable (fun _ : Shape.Index rest => target) index.2)
      (Space.coordinate_measurable
        (fun _ : Fin extent => Space.pi fun _ : Shape.Index rest => target) index.1)

/-- Write `row` into row `coordinate` of `table`. -/
private def writeRow {extent : Nat} {rest : Shape} (table : Shape.Index (extent :: rest) → result)
    (coordinate : Fin extent) (row : Shape.Index rest → result) :
    Shape.Index (extent :: rest) → result :=
  fun index : Fin extent × Shape.Index rest =>
    Kernel.Site.replace (α := fun _ : Fin extent => Shape.Index rest → result)
      (fun position inner => table (position, inner)) coordinate row index.1 index.2

private theorem writeRow_same {extent : Nat} {rest : Shape}
    (table : Shape.Index (extent :: rest) → result) (coordinate : Fin extent)
    (row : Shape.Index rest → result) (inner : Shape.Index rest) :
    writeRow table coordinate row (coordinate, inner) = row inner :=
  congrFun (Kernel.Site.replace_same (α := fun _ : Fin extent => Shape.Index rest → result)
    (fun position inner => table (position, inner)) coordinate row) inner

private theorem writeRow_of_ne {extent : Nat} {rest : Shape}
    (table : Shape.Index (extent :: rest) → result) {coordinate position : Fin extent}
    (row : Shape.Index rest → result) (inner : Shape.Index rest)
    (distinct : position ≠ coordinate) :
    writeRow table coordinate row (position, inner) = table (position, inner) :=
  congrFun (Kernel.Site.replace_of_ne (α := fun _ : Fin extent => Shape.Index rest → result)
    (fun position inner => table (position, inner)) row distinct) inner

private theorem writeRow_measurable {extent : Nat} {rest : Shape}
    (table : Shape.Index (extent :: rest) → result) (coordinate : Fin extent) :
    MeasurableMap (Space.pi fun _ : Shape.Index rest => target)
      (Space.pi fun _ : Shape.Index (extent :: rest) => target) (writeRow table coordinate) :=
  MeasurableMap.comp (rows_measurable extent rest)
    (Kernel.Site.replace_value_measurable
      (spaces := fun _ : Fin extent => Space.pi fun _ : Shape.Index rest => target)
      (fun position inner => table (position, inner)) coordinate)

/-- One row: refreshing the sites of row `coordinate`, in the rest's
enumeration order, refreshes the row as a table of its own and writes it
back. -/
private theorem refresh_row {extent : Nat} {rest : Shape} (coordinate : Fin extent)
    (reference : Shape.Index (extent :: rest) → Measure target)
    (referenceFinite : ∀ index, Measure.SFinite (reference index))
    (table : Shape.Index (extent :: rest) → result) :
    Kernel.Site.refresh (spaces := fun _ : Shape.Index (extent :: rest) => target)
        ((Shape.enumerate rest).map fun index => (coordinate, index)) reference referenceFinite
        table =
      (Kernel.Site.refresh (spaces := fun _ : Shape.Index rest => target) (Shape.enumerate rest)
        (fun index => reference (coordinate, index))
        (fun index => referenceFinite (coordinate, index))
        (fun index => table (coordinate, index))).map (writeRow table coordinate)
        (writeRow_measurable table coordinate) := by
  have self : table = writeRow table coordinate (fun index => table (coordinate, index)) := by
    funext index
    obtain ⟨position, inner⟩ := index
    by_cases same : position = coordinate
    · subst same
      rw [writeRow_same]
    · rw [writeRow_of_ne _ _ _ same]
  have equivariant : ∀ (row : Shape.Index rest → result) (index : Shape.Index rest)
      (value : result),
      writeRow table coordinate (Kernel.Site.replace row index value) =
        Kernel.Site.replace (writeRow table coordinate row) (coordinate, index) value := by
    intro row index value
    funext site
    obtain ⟨position, inner⟩ := site
    by_cases same : position = coordinate
    · subst same
      rw [writeRow_same]
      by_cases sameInner : inner = index
      · subst sameInner
        rw [Kernel.Site.replace_same, Kernel.Site.replace_same]
      · have distinct : ((position, inner) : Shape.Index (extent :: rest)) ≠ (position, index) :=
          fun equal => sameInner (congrArg Prod.snd equal)
        rw [Kernel.Site.replace_of_ne _ _ sameInner]
        unfold Kernel.Site.replace
        split
        · next equal => exact absurd equal distinct
        · exact (writeRow_same table position row inner).symm
    · have distinct : ((position, inner) : Shape.Index (extent :: rest)) ≠ (coordinate, index) :=
        fun equal => same (congrArg Prod.fst equal)
      rw [writeRow_of_ne _ _ _ same]
      unfold Kernel.Site.replace
      split
      · next equal => exact absurd equal distinct
      · exact (writeRow_of_ne table row inner same).symm
  exact (congrArg (fun point => Kernel.Site.refresh
      (spaces := fun _ : Shape.Index (extent :: rest) => target)
      ((Shape.enumerate rest).map fun index => (coordinate, index)) reference referenceFinite
      point) self).trans
    (refresh_map_embedding (lanes := Shape.Index rest) (sites := Shape.Index (extent :: rest))
      (fun index => (coordinate, index)) (writeRow table coordinate)
      (writeRow_measurable table coordinate) equivariant reference referenceFinite
      (Shape.enumerate rest) (fun index => table (coordinate, index)))

/-- The rows of a shaped table: refreshing the sites of the listed rows, row by
row, is refreshing those rows as the coordinates of a table of rows, when each
row's own refresh is its reference. -/
private theorem refresh_rows {extent : Nat} {rest : Shape}
    (reference : Shape.Index (extent :: rest) → Measure target)
    (referenceFinite : ∀ index, Measure.SFinite (reference index))
    (rowReference : Fin extent → Measure (Space.pi fun _ : Shape.Index rest => target))
    (rowFinite : ∀ coordinate, Measure.SFinite (rowReference coordinate))
    (rowRefresh : ∀ (coordinate : Fin extent) (row : Shape.Index rest → result),
      Kernel.Site.refresh (spaces := fun _ : Shape.Index rest => target) (Shape.enumerate rest)
        (fun index => reference (coordinate, index))
        (fun index => referenceFinite (coordinate, index)) row = rowReference coordinate) :
    (coordinates : List (Fin extent)) → (table : Shape.Index (extent :: rest) → result) →
      Kernel.Site.refresh (spaces := fun _ : Shape.Index (extent :: rest) => target)
          (coordinates.flatMap fun coordinate =>
            (Shape.enumerate rest).map fun index => (coordinate, index))
          reference referenceFinite table =
        (Kernel.Site.refresh
          (spaces := fun _ : Fin extent => Space.pi fun _ : Shape.Index rest => target)
          coordinates rowReference rowFinite
          (fun coordinate index => table (coordinate, index))).map
          (fun (rows : Fin extent → Shape.Index rest → result)
            (index : Fin extent × Shape.Index rest) => rows index.1 index.2)
          (rows_measurable extent rest)
  | [], table => by
      show Measure.dirac _ table = (Measure.dirac _ _).map _ (rows_measurable extent rest)
      exact (Measure.map_dirac
        (fun (rows : Fin extent → Shape.Index rest → result)
          (index : Fin extent × Shape.Index rest) => rows index.1 index.2)
        (rows_measurable extent rest) (fun coordinate index => table (coordinate, index))).symm
  | coordinate :: coordinates, table => by
      rw [List.flatMap_cons, Kernel.Site.refresh_append, Kernel.comp_apply,
        refresh_row coordinate reference referenceFinite table, rowRefresh, Measure.bind_map,
        Kernel.Site.refresh_cons, Kernel.comp_apply, Kernel.Site.Step.const_run_apply,
        Measure.bind_map, Measure.map_bind]
      apply congrArg (Measure.bind (rowReference coordinate))
      apply Kernel.ext
      intro row
      rw [Kernel.precomp_apply, Kernel.map_apply, Kernel.precomp_apply]
      exact refresh_rows reference referenceFinite rowReference rowFinite rowRefresh coordinates
        (writeRow table coordinate row)

/-- Refreshing every index of a shape, in enumeration order, from the factors
of a shaped product at one input, is that product at the input, whatever table
it starts from. -/
@[trust_claim] theorem refresh_enumerate {carrier : Type} {source : Space carrier} {grade : Grade} :
    (shape : Shape) → (family : Shape.Index shape → GradedKernel source target grade) →
      (input : carrier) →
      (finite : ∀ index, Measure.SFinite ((family index).kernel input)) →
      (table : Shape.Index shape → result) →
      Kernel.Site.refresh (spaces := fun _ : Shape.Index shape => target) (Shape.enumerate shape)
          (fun index => (family index).kernel input) finite table =
        (GradedKernel.product shape family).kernel input
  | [], family, input, finite, table => by
      change Kernel.Site.refresh (spaces := fun _ : Shape.Index [] => target)
          [(() : Shape.Index [])] (fun index => (family index).kernel input) finite table =
        ((family ()).kernel input).map (fun value _ => value)
          (Space.pi_measurable fun _ => MeasurableMap.identity target)
      rw [Kernel.Site.refresh_singleton, Kernel.Site.Step.const_run_apply]
      apply Measure.map_congr_function
      funext value index
      cases index
      exact Kernel.Site.replace_same table () value
  | extent :: rest, family, input, finite, table => by
      refine (refresh_rows (fun index => (family index).kernel input) finite
        (fun coordinate =>
          (GradedKernel.product rest fun index => family (coordinate, index)).kernel input)
        (fun coordinate =>
          (GradedKernel.product rest fun index => family (coordinate, index)).sfinite.measure
            input)
        (fun coordinate row => refresh_enumerate rest (fun index => family (coordinate, index))
          input (fun index => finite (coordinate, index)) row)
        (List.finRange extent) table).trans ?_
      exact congrArg
        (fun measure => Measure.map measure _ (rows_measurable (target := target) extent rest))
        (refresh_finRange extent
          (fun coordinate => GradedKernel.product rest fun index => family (coordinate, index))
          input
          (fun coordinate =>
            (GradedKernel.product rest fun index => family (coordinate, index)).sfinite.measure
              input)
          (fun coordinate index => table (coordinate, index)))

end Refresh

/-! ### The unrolled program -/

section Code

variable {context : Ctx} {shape : Shape} {argument ty : Ty}

/-- Read the body's argument at the lane `lane` names, and every other variable
in place. The context gains a new head, which `lane` may read. -/
def laneAt {head : Ty} (values : context ⊢ argument^shape)
    (lane : Val (head :: context) (.index shape)) :
    RePPL.Ch.Substitution (argument :: context) (head :: context) := fun boundVar =>
  match boundVar with
  | .head => .tensorIndex (values.rename (Renaming.weaken head)) lane
  | .tail inner => .var (.tail inner)

/-- Write the head into lane `lane` of the tensor beneath it. -/
def unrollWrite (lane : Shape.Index shape) :
    Val (ty :: .tensor shape ty :: context) (.tensor shape ty) :=
  .tabulate (.ite (.indexEq (.var .head) (.literal (.index shape) lane)) (.var (.tail .head))
    (.tensorIndex (.var (.tail (.tail .head))) (.var .head)))

/-- One lane of the chain: run the body at the lane's entry of `values`, and
write the draw into the lane. -/
def unrollStep (values : context ⊢ argument^shape) (lane : Shape.Index shape) :
    {grade : Grade} → Code (argument :: context) grade ty →
      Code (.tensor shape ty :: context) grade (.tensor shape ty)
  | .prob, body =>
      .bind (body.subst (laneAt values (.literal (.index shape) lane))) (.ret (unrollWrite lane))
  | .sfin, body =>
      .bind (body.subst (laneAt values (.literal (.index shape) lane))) (.ret (unrollWrite lane))

/-- Bind at a grade the caller names. A grade joined with itself is that grade
again, so a fold of these binds keeps one grade. -/
def gradedBind {first : Ty} : {grade : Grade} → Code context grade first →
    Code (first :: context) grade ty → Code context grade ty
  | .prob, source, continuation => .bind source continuation
  | .sfin, source, continuation => .bind source continuation

/-- Return a value at a grade the caller names. -/
def gradedRet : (grade : Grade) → (context ⊢ ty) → Code context grade ty
  | .prob, value => .ret value
  | .sfin, value => .lift (.ret value)

/-- The lane steps of `lanes`, in order, after `start`. -/
def unrollFrom {grade : Grade} (values : context ⊢ argument^shape)
    (body : Code (argument :: context) grade ty) (lanes : List (Shape.Index shape))
    (start : Code context grade (.tensor shape ty)) : Code context grade (.tensor shape ty) :=
  lanes.foldl (fun program lane => gradedBind program (unrollStep values lane body)) start

/-- A `vmap` unrolled into its chain of binds, from an initial tensor that
every lane overwrites. -/
def unroll {grade : Grade} (values : context ⊢ argument^shape)
    (body : Code (argument :: context) grade ty) (initial : context ⊢ ty^shape) :
    Code context grade (.tensor shape ty) :=
  unrollFrom values body (Shape.enumerate shape) (gradedRet grade initial)

end Code

/-! ### Reading a lane and writing it -/

section Lanes

variable {context : Ctx} {shape : Shape} {argument ty head : Ty}
  {environment : FirstOrderContext context}

/-- Reading a lane is pure when the values and the lane are. -/
theorem laneAt_pure (environment : FirstOrderContext context) {values : context ⊢ argument^shape}
    (valuesPure : Pure values) {lane : Val (head :: context) (.index shape)} (lanePure : Pure lane) :
    ∀ {ty : Ty} (boundVar : Var (argument :: context) ty), Pure (laneAt values lane boundVar)
  | _, .head => Bool.and_eq_true_iff.mpr ⟨(values.admitted_rename _).trans valuesPure, lanePure⟩
  | _, .tail boundVar => (environment.lookup boundVar).total

/-- Reading a lane is a measurable substitution when the values and the lane
are measurable. -/
theorem laneAt_measurable (argumentType : FirstOrder argument) (headType : FirstOrder head)
    {values : context ⊢ argument^shape} {valuesPure : Pure values}
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values valuesPure)
    {lane : Val (head :: context) (.index shape)} {lanePure : Pure lane}
    (laneMeasurable : ValueMeasurable (FirstOrderContext.cons headType environment)
      (.index shape) lane lanePure) :
    MeasurableSubstitution (FirstOrderContext.cons argumentType environment)
      (FirstOrderContext.cons headType environment) (laneAt values lane) where
  pure := laneAt_pure environment valuesPure lanePure
  measurable := fun boundVar => by
    cases boundVar with
    | head =>
        exact ValueMeasurable.tensorIndex (elementType := argumentType)
          (ValueMeasurable.rename valuesMeasurable (FirstOrderContext.cons headType environment)
            (Renaming.weaken head)) laneMeasurable
    | tail boundVar =>
        exact ValueMeasurable.var (FirstOrderContext.cons headType environment) (.tail boundVar)

/-- Reading a lane evaluates the values at the lane, beneath the new head. -/
theorem laneAt_eval (values : context ⊢ argument^shape) (valuesPure : Pure values)
    (lane : Val (head :: context) (.index shape)) (lanePure : Pure lane)
    (images : ∀ {ty : Ty} (boundVar : Var (argument :: context) ty),
      Pure (laneAt values lane boundVar))
    (headValue : head.denote base) (input : Env base context) :
    RePPL.Ch.Substitution.eval base (laneAt values lane) images (headValue, input) =
      (values.eval base valuesPure input (lane.eval base lanePure (headValue, input)), input) := by
  apply Env.ext
  intro ty boundVar
  simp only [RePPL.Ch.Substitution.eval, Var.get_tabulate]
  cases boundVar with
  | head =>
      change (values.rename (Renaming.weaken head)).eval base _ (headValue, input)
        (lane.eval base _ (headValue, input)) = _
      rw [Phrase.eval_rename]
      simp only [JDen.comap, Renaming.eval_weaken]
      rfl
  | tail inner => rfl

/-- Writing a lane is pure at a first-order element type. -/
theorem unrollWrite_pure (result : FirstOrder ty) (lane : Shape.Index shape) :
    Pure (unrollWrite (ty := ty) (context := context) lane) := by
  have total := result.total
  simp [Pure, unrollWrite, Phrase.admitted, Ty.total, total]

theorem unrollWrite_measurable (environment : FirstOrderContext context)
    (result : FirstOrder ty) (lane : Shape.Index shape) :
    ValueMeasurable (FirstOrderContext.cons result
        (FirstOrderContext.cons (.tensor shape result) environment))
      (.tensor shape result) (unrollWrite lane) (unrollWrite_pure result lane) :=
  let laneEnvironment := FirstOrderContext.cons (.index shape) (FirstOrderContext.cons result
    (FirstOrderContext.cons (.tensor shape result) environment))
  ValueMeasurable.tabulate (elementType := result) (ValueMeasurable.ite (result := result)
    (ValueMeasurable.indexEq (ValueMeasurable.var laneEnvironment .head)
      (ValueMeasurable.literal laneEnvironment (.index shape) lane))
    (ValueMeasurable.var laneEnvironment (.tail .head))
    (ValueMeasurable.tensorIndex (elementType := result)
      (ValueMeasurable.var laneEnvironment (.tail (.tail .head)))
      (ValueMeasurable.var laneEnvironment .head)))

/-- Writing a lane replaces that one entry of the tensor. -/
theorem unrollWrite_eval (lane : Shape.Index shape)
    (pure : Pure (unrollWrite (ty := ty) (context := context) lane)) (value : ty.denote base)
    (table : Shape.Index shape → ty.denote base) (input : Env base context) :
    (unrollWrite lane).eval base pure (value, table, input) =
      Kernel.Site.replace table lane value := by
  funext index
  change (Phrase.ite (.indexEq (.var .head) (.literal (.index shape) lane)) (.var (.tail .head))
    (.tensorIndex (.var (.tail (.tail .head))) (.var .head))).eval base pure
      (index, value, table, input) = _
  simp only [Phrase.eval]
  split
  · next equal =>
      have same : index = lane := Shape.indexEqual_iff.mp equal
      subst same
      exact (Kernel.Site.replace_same table index value).symm
  · next differ =>
      have distinct : index ≠ lane := fun same =>
        Bool.false_ne_true (differ.symm.trans (Shape.indexEqual_iff.mpr same))
      exact (Kernel.Site.replace_of_ne table value distinct).symm

end Lanes

/-! ### The chain's interpretation -/

section Interpretation

variable {context : Ctx} {shape : Shape} {argument ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}
  {values : context ⊢ argument^shape} {valuesPure : Pure values}

/-- A graded bind interprets as the bind of its parts. -/
noncomputable def gradedBindInterpretation {first : Ty} {firstType : FirstOrder first} :
    {grade : Grade} → {source : Code context grade first} →
      {continuation : Code (first :: context) grade ty} →
      Interpretation environment firstType source →
      Interpretation (FirstOrderContext.cons firstType environment) result continuation →
      Interpretation environment result (gradedBind source continuation)
  | .prob, _, _, sourceInterpretation, continuationInterpretation =>
      sourceInterpretation.bind continuationInterpretation
  | .sfin, _, _, sourceInterpretation, continuationInterpretation =>
      sourceInterpretation.bind continuationInterpretation

theorem gradedBindInterpretation_apply {first : Ty} {firstType : FirstOrder first}
    {grade : Grade} {source : Code context grade first}
    {continuation : Code (first :: context) grade ty}
    (sourceInterpretation : Interpretation environment firstType source)
    (continuationInterpretation :
      Interpretation (FirstOrderContext.cons firstType environment) result continuation)
    (input : Env base context) :
    (gradedBindInterpretation sourceInterpretation continuationInterpretation).meaning.kernel
        input =
      (sourceInterpretation.meaning.kernel input).bind
        (continuationInterpretation.meaning.kernel.precomp (fun value => (value, input))
          (Space.pair_measurable (MeasurableMap.identity firstType.space)
            (MeasurableMap.constant firstType.space environment.space input))) := by
  cases grade
  all_goals
    exact Meaning.bind_apply sourceInterpretation.meaning continuationInterpretation.meaning input

/-- A graded return interprets as the return of its value. -/
noncomputable def gradedRetInterpretation {value : context ⊢ ty} {pure : Pure value}
    (measurable : ValueMeasurable environment result value pure) :
    (grade : Grade) → Interpretation environment result (gradedRet grade value)
  | .prob => Interpretation.ret value measurable
  | .sfin => (Interpretation.ret value measurable).lift

theorem gradedRetInterpretation_apply {value : context ⊢ ty} {pure : Pure value}
    (measurable : ValueMeasurable environment result value pure) (grade : Grade)
    (input : Env base context) :
    (gradedRetInterpretation measurable grade).meaning.kernel input =
      Measure.dirac result.space (value.eval base pure input) := by
  cases grade <;> rfl

/-- The body read at a literal lane, beneath the tensor. -/
noncomputable def laneBodyInterpretation (argumentType : FirstOrder argument)
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values valuesPure)
    (lane : Shape.Index shape) {grade : Grade} {body : Code (argument :: context) grade ty}
    (bodyInterpretation :
      Interpretation (FirstOrderContext.cons argumentType environment) result body) :
    Interpretation (FirstOrderContext.cons (.tensor shape result) environment) result
      (body.subst (laneAt values (.literal (.index shape) lane))) :=
  bodyInterpretation.subst _ _
    (laneAt_measurable argumentType (.tensor shape result) valuesMeasurable
      (ValueMeasurable.literal _ (.index shape) lane))

theorem laneBodyInterpretation_apply (argumentType : FirstOrder argument)
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values valuesPure)
    (lane : Shape.Index shape) {grade : Grade} {body : Code (argument :: context) grade ty}
    (bodyInterpretation :
      Interpretation (FirstOrderContext.cons argumentType environment) result body)
    (table : Shape.Index shape → ty.denote base) (input : Env base context) :
    (laneBodyInterpretation argumentType valuesMeasurable lane bodyInterpretation).meaning.kernel
        (table, input) =
      bodyInterpretation.meaning.kernel (values.eval base valuesPure input lane, input) :=
  congrArg (fun environmentValue => bodyInterpretation.meaning.kernel environmentValue)
    (laneAt_eval (head := .tensor shape ty) values valuesPure (.literal (.index shape) lane) rfl
      (laneAt_measurable argumentType (.tensor shape result) valuesMeasurable
        (ValueMeasurable.literal _ (.index shape) lane)).pure table input)

/-- A lane step's interpretation, from the body's. -/
noncomputable def unrollStepInterpretation (argumentType : FirstOrder argument)
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values valuesPure)
    (lane : Shape.Index shape) :
    {grade : Grade} → {body : Code (argument :: context) grade ty} →
      Interpretation (FirstOrderContext.cons argumentType environment) result body →
      Interpretation (FirstOrderContext.cons (.tensor shape result) environment)
        (.tensor shape result) (unrollStep values lane body)
  | .prob, _, bodyInterpretation =>
      (laneBodyInterpretation argumentType valuesMeasurable lane bodyInterpretation).bind
        (Interpretation.ret (unrollWrite lane) (unrollWrite_measurable environment result lane))
  | .sfin, _, bodyInterpretation =>
      (laneBodyInterpretation argumentType valuesMeasurable lane bodyInterpretation).bind
        (Interpretation.ret (unrollWrite lane) (unrollWrite_measurable environment result lane))

/-- A lane step draws the body at the lane's entry and writes it into the
lane. -/
theorem unrollStepInterpretation_apply (argumentType : FirstOrder argument)
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values valuesPure)
    (lane : Shape.Index shape) {grade : Grade} {body : Code (argument :: context) grade ty}
    (bodyInterpretation :
      Interpretation (FirstOrderContext.cons argumentType environment) result body)
    (table : Shape.Index shape → ty.denote base) (input : Env base context) :
    (unrollStepInterpretation argumentType valuesMeasurable lane
        bodyInterpretation).meaning.kernel (table, input) =
      (bodyInterpretation.meaning.kernel (values.eval base valuesPure input lane, input)).map
        (Kernel.Site.replace table lane)
        (Kernel.Site.replace_value_measurable
          (spaces := fun _ : Shape.Index shape => result.space) table lane) := by
  cases grade
  all_goals
    refine (Interpretation.bind_ret_apply
      (laneBodyInterpretation argumentType valuesMeasurable lane bodyInterpretation)
      (unrollWrite lane) (unrollWrite_measurable environment result lane) (table, input)).trans ?_
    rw [laneBodyInterpretation_apply]
    exact Measure.map_congr_function _ _ _ (funext fun sampled =>
      unrollWrite_eval lane (unrollWrite_pure result lane) sampled table input)

/-- The chain's interpretation over `lanes`, from the start's. -/
noncomputable def unrollFromInterpretation (argumentType : FirstOrder argument)
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values valuesPure)
    {grade : Grade} {body : Code (argument :: context) grade ty}
    (bodyInterpretation :
      Interpretation (FirstOrderContext.cons argumentType environment) result body) :
    (lanes : List (Shape.Index shape)) → {start : Code context grade (.tensor shape ty)} →
      Interpretation environment (.tensor shape result) start →
      Interpretation environment (.tensor shape result) (unrollFrom values body lanes start)
  | [], _, startInterpretation => startInterpretation
  | lane :: lanes, _, startInterpretation =>
      unrollFromInterpretation argumentType valuesMeasurable bodyInterpretation lanes
        (gradedBindInterpretation startInterpretation
          (unrollStepInterpretation argumentType valuesMeasurable lane bodyInterpretation))

/-- The chain over `lanes` is the start, then a refresh of those lanes from the
body's laws at their entries. -/
theorem unrollFromInterpretation_apply (argumentType : FirstOrder argument)
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values valuesPure)
    {grade : Grade} {body : Code (argument :: context) grade ty}
    (bodyInterpretation :
      Interpretation (FirstOrderContext.cons argumentType environment) result body) :
    (lanes : List (Shape.Index shape)) → {start : Code context grade (.tensor shape ty)} →
      (startInterpretation : Interpretation environment (.tensor shape result) start) →
      (input : Env base context) →
      (unrollFromInterpretation argumentType valuesMeasurable bodyInterpretation lanes
          startInterpretation).meaning.kernel input =
        (startInterpretation.meaning.kernel input).bind
          (Kernel.Site.refresh (spaces := fun _ : Shape.Index shape => result.space) lanes
            (fun lane => bodyInterpretation.meaning.kernel
              (values.eval base valuesPure input lane, input))
            (fun lane => bodyInterpretation.meaning.sfinite.measure
              (values.eval base valuesPure input lane, input)))
  | [], _, startInterpretation, input => by
      show startInterpretation.meaning.kernel input = (startInterpretation.meaning.kernel input).bind
        (Kernel.deterministic (fun point => point) (MeasurableMap.identity _))
      rw [Measure.bind_deterministic, Measure.map_id]
  | lane :: lanes, _, startInterpretation, input => by
      refine (unrollFromInterpretation_apply argumentType valuesMeasurable bodyInterpretation
        lanes (gradedBindInterpretation startInterpretation
          (unrollStepInterpretation argumentType valuesMeasurable lane bodyInterpretation))
        input).trans ?_
      rw [gradedBindInterpretation_apply, Measure.bind_assoc]
      apply congrArg (Measure.bind (startInterpretation.meaning.kernel input))
      apply Kernel.ext
      intro table
      rw [Kernel.comp_apply, Kernel.Site.refresh_cons, Kernel.comp_apply, Kernel.precomp_apply,
        Kernel.Site.Step.const_run_apply, unrollStepInterpretation_apply] <;> rfl

/-- The unrolled chain's interpretation, from the body's and the initial
tensor's evidence. -/
noncomputable def unrollInterpretation (argumentType : FirstOrder argument)
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values valuesPure)
    {grade : Grade} {body : Code (argument :: context) grade ty}
    (bodyInterpretation :
      Interpretation (FirstOrderContext.cons argumentType environment) result body)
    {initial : context ⊢ ty^shape} {initialPure : Pure initial}
    (initialMeasurable :
      ValueMeasurable environment (.tensor shape result) initial initialPure) :
    Interpretation environment (.tensor shape result) (unroll values body initial) :=
  unrollFromInterpretation argumentType valuesMeasurable bodyInterpretation
    (Shape.enumerate shape) (gradedRetInterpretation initialMeasurable grade)

/-- The unrolled chain has the kernel of the `vmap` of the same body. -/
theorem unrollInterpretation_kernel (argumentType : FirstOrder argument)
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values valuesPure)
    {grade : Grade} {body : Code (argument :: context) grade ty}
    (bodyInterpretation :
      Interpretation (FirstOrderContext.cons argumentType environment) result body)
    {initial : context ⊢ ty^shape} {initialPure : Pure initial}
    (initialMeasurable :
      ValueMeasurable environment (.tensor shape result) initial initialPure) :
    (unrollInterpretation argumentType valuesMeasurable bodyInterpretation
        initialMeasurable).meaning.kernel =
      (Meaning.vmap argumentType values valuesMeasurable bodyInterpretation.meaning).kernel := by
  apply Kernel.ext
  intro input
  refine (unrollFromInterpretation_apply argumentType valuesMeasurable bodyInterpretation
    (Shape.enumerate shape) (gradedRetInterpretation initialMeasurable grade) input).trans ?_
  rw [gradedRetInterpretation_apply, Measure.dirac_bind]
  exact refresh_enumerate (source := environment.space) shape
    (fun index => GradedKernel.precomp
      ⟨bodyInterpretation.meaning.kernel, bodyInterpretation.meaning.sfinite,
        bodyInterpretation.meaning.probability⟩
      (fun input => (values.eval base valuesPure input index, input))
      (Space.pair_measurable
        (MeasurableMap.comp (Space.coordinate_measurable _ index) valuesMeasurable)
        (MeasurableMap.identity environment.space)))
    input
    (fun index => bodyInterpretation.meaning.sfinite.measure
      (values.eval base valuesPure input index, input))
    (initial.eval base initialPure input)

/-- A chain whose lanes follow a start: the start is interpreted when the chain
is. -/
private theorem unrollFrom_start {grade : Grade} {body : Code (argument :: context) grade ty}
    {tensorType : FirstOrder (.tensor shape ty)} :
    (lanes : List (Shape.Index shape)) → {start : Code context grade (.tensor shape ty)} →
      Nonempty (Interpretation environment tensorType (unrollFrom values body lanes start)) →
      Nonempty (Interpretation environment tensorType start)
  | [], _, interpreted => interpreted
  | lane :: lanes, start, interpreted => by
      obtain ⟨interpretation⟩ :=
        unrollFrom_start lanes (start := gradedBind start (unrollStep values lane body)) interpreted
      cases grade
      all_goals
        obtain ⟨_, sourceMeaning, _, sourceDerivation, _, _⟩ := interpretation.derivation
        exact ⟨⟨sourceMeaning, sourceDerivation⟩⟩

/-- An interpreted return carries its value's evidence. -/
private theorem gradedRet_evidence {value : context ⊢ ty} {resultType : FirstOrder ty} :
    (grade : Grade) → Nonempty (Interpretation environment resultType (gradedRet grade value)) →
      ∃ pure : Pure value, ValueMeasurable environment resultType value pure
  | .prob, ⟨interpretation⟩ => by
      obtain ⟨pure, measurable, _⟩ := interpretation.derivation
      exact ⟨pure, measurable⟩
  | .sfin, ⟨interpretation⟩ => by
      obtain ⟨_, ⟨pure, measurable, _⟩, _⟩ := interpretation.derivation
      exact ⟨pure, measurable⟩

/-- The unrolling law: a `vmap` over a static shape and its unrolled chain of
binds have one kernel, whatever tensor the chain starts from. -/
@[trust_claim] theorem unroll_kernel {grade : Grade} {body : Code (argument :: context) grade ty}
    {initial : context ⊢ ty^shape} {tensorType : FirstOrder (.tensor shape ty)}
    (mapped : Interpretation environment tensorType (.vmap values body))
    (unrolled : Interpretation environment tensorType (unroll values body initial)) :
    mapped.meaning.kernel = unrolled.meaning.kernel := by
  obtain ⟨argumentType, _, measurable, bodyMeaning, bodyDerivation, equal⟩ := mapped.derivation
  obtain ⟨_, initialMeasurable⟩ := gradedRet_evidence grade
    (unrollFrom_start (Shape.enumerate shape) (start := gradedRet grade initial) ⟨unrolled⟩)
  let bodyInterpretation : Interpretation (FirstOrderContext.cons argumentType environment)
      tensorType.tensor_element body := ⟨bodyMeaning, bodyDerivation⟩
  rw [equal]
  exact (unrollInterpretation_kernel argumentType measurable bodyInterpretation
      initialMeasurable).symm.trans
    (Interpretation.unique
      (unrollInterpretation argumentType measurable bodyInterpretation initialMeasurable)
      unrolled)

/-- An interpreted `vmap` unrolls to an interpreted chain from any measurable
initial tensor. -/
@[trust_claim] theorem unroll_interpreted {grade : Grade} {body : Code (argument :: context) grade ty}
    {initial : context ⊢ ty^shape} {tensorType : FirstOrder (.tensor shape ty)}
    (mapped : Nonempty (Interpretation environment tensorType (.vmap values body)))
    {initialPure : Pure initial}
    (initialMeasurable : ValueMeasurable environment tensorType initial initialPure) :
    Nonempty (Interpretation environment tensorType (unroll values body initial)) := by
  obtain ⟨mapped⟩ := mapped
  obtain ⟨argumentType, _, measurable, bodyMeaning, bodyDerivation, _⟩ := mapped.derivation
  exact ⟨unrollInterpretation argumentType measurable
    (⟨bodyMeaning, bodyDerivation⟩ :
      Interpretation (FirstOrderContext.cons argumentType environment)
        tensorType.tensor_element body)
    initialMeasurable⟩

end Interpretation

end RePPL.Ch.Semantics
