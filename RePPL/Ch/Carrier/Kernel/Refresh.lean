module

public import RePPL.Ch.Syntax.Shape
public import RePPL.Ch.Carrier.Kernel.Rows
public import Probability.Measure.Kernel.Site.Scan
public import Probability.Measure.Kernel.Composition.Bind.Transport
public import Probability.Measure.Kernel.Product.Transport
meta import Trust.Claim

@[expose] public section

/-! # Refreshing every site of a shaped table

Probability's site refresh writes a fresh draw into each listed site of a table in
turn. `refresh_enumerate` proves that refreshing every index of a shape, in the
order `Shape.enumerate` lists them, from the factors of a shaped product, is
that product at the input, whatever table the refresh starts from. Refreshing
the sites of a smaller index embedded in a larger table is the smaller refresh
pushed forward by the embedding (`refresh_map_embedding`), and a one-axis
refresh is the finite product (`refresh_finRange`). The `vmap` unrolling law in
[Meaning/Reading/UnrollLaw](../../Meaning/Reading/UnrollLaw.lean) reads its chain
through these results.
-/

set_option autoImplicit false

namespace RePPL.Ch.Carrier.Kernel.Refresh

open Probability.Measure Probability.Measure.Real Probability.Real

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
    (order : List lanes) →
      (table : lanes → result) →
      Kernel.Site.refresh (spaces := fun _ : sites => target) (order.map embedSite) reference
          referenceFinite (embed table) =
        (Kernel.Site.refresh (spaces := fun _ : lanes => target) order
            (fun lane => reference (embedSite lane)) (fun lane => referenceFinite (embedSite lane))
            table).map
          embed embedMeasurable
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
theorem refresh_finRange {carrier : Type} {source : Space carrier} {grade : Syntax.Type.Grade} :
    (extent : Nat) →
      (family : Fin extent → GradedKernel source target grade) →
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
            Kernel.Site.replace (Fin.cases (motive := fun _ => result) value rest) coordinate.succ
              entry := by
        intro rest coordinate entry
        funext position
        induction position using Fin.cases with
        | zero =>
            exact (Kernel.Site.replace_of_ne (Fin.cases (motive := fun _ => result) value rest)
              entry (Fin.succ_ne_zero coordinate).symm).symm
        | succ position =>
            by_cases same : position = coordinate
            · subst same
              exact (Kernel.Site.replace_same rest position entry).trans (Kernel.Site.replace_same
                (Fin.cases (motive := fun _ => result) value rest) position.succ entry).symm
            · exact (Kernel.Site.replace_of_ne rest entry same).trans (Kernel.Site.replace_of_ne
                (Fin.cases (motive := fun _ => result) value rest) entry
                (fun equal : position.succ = coordinate.succ => same (Fin.succ_inj.mp equal))).symm
      have embedMeasurable : MeasurableMap (Space.pi fun _ : Fin extent => target)
          (Space.pi fun _ : Fin (extent + 1) => target)
          (fun rest => Fin.cases (motive := fun _ => result) value rest) :=
        MeasurableMap.comp (GradedKernel.cons_measurable target extent)
          (Kernel.pair_left_measurable (source := target)
            (target := Space.pi fun _ : Fin extent => target) value)
      rw [separated,
          refresh_map_embedding Fin.succ
            (fun rest => Fin.cases (motive := fun _ => result) value rest) embedMeasurable
            equivariant (fun coordinate => (family coordinate).kernel input) finite
            (List.finRange extent) (fun coordinate => table coordinate.succ),
          refresh_finRange extent (fun coordinate => family coordinate.succ) input
            (fun coordinate => finite coordinate.succ)
            (fun coordinate => table coordinate.succ)] <;> rfl

/-- Refreshing every index of a shape, in enumeration order, from the factors
of a shaped product at one input, is that product at the input, whatever table
it starts from. -/
@[trust_claim] theorem refresh_enumerate {carrier : Type} {source : Space carrier}
    {grade : Syntax.Type.Grade} (shape : Syntax.Type.Shape)
    (family : Syntax.Type.Shape.Index shape → GradedKernel source target grade) (input : carrier)
    (finite : ∀ index, Measure.SFinite ((family index).kernel input))
    (table : Syntax.Type.Shape.Index shape → result) :
    Kernel.Site.refresh (spaces := fun _ : Syntax.Type.Shape.Index shape => target)
        (Syntax.Type.Shape.enumerate shape) (fun index => (family index).kernel input) finite
        table = (GradedKernel.product shape family).kernel input := by
  have equivariant : ∀ (flat : Fin (Syntax.Type.Shape.size shape) → result)
      (place : Fin (Syntax.Type.Shape.size shape)) (value : result),
      GradedKernel.readPositions shape (Kernel.Site.replace flat place value) =
        Kernel.Site.replace (GradedKernel.readPositions shape flat)
          (Syntax.Type.Shape.unposition shape place) value := by
    intro flat place value
    funext index
    by_cases same : index = Syntax.Type.Shape.unposition shape place
    · subst same
      show Kernel.Site.replace flat place value
          (Syntax.Type.Shape.position shape (Syntax.Type.Shape.unposition shape place)) = _
      rw [Syntax.Type.Shape.position_unposition, Kernel.Site.replace_same, Kernel.Site.replace_same]
    · have distinct : Syntax.Type.Shape.position shape index ≠ place := fun equal =>
        same (by rw [← equal, Syntax.Type.Shape.unposition_position])
      show Kernel.Site.replace flat place value (Syntax.Type.Shape.position shape index) = _
      rw [Kernel.Site.replace_of_ne _ _ distinct, Kernel.Site.replace_of_ne _ _ same]
      rfl
  have restart : table =
      GradedKernel.readPositions shape fun place => table (Syntax.Type.Shape.unposition shape place) :=
    funext fun index => congrArg table (Syntax.Type.Shape.unposition_position shape index).symm
  rw [Syntax.Type.Shape.enumerate_positions,
    show List.ofFn (Syntax.Type.Shape.unposition shape) =
        (List.finRange (Syntax.Type.Shape.size shape)).map (Syntax.Type.Shape.unposition shape) from List.map_ofFn.symm,
    restart,
    refresh_map_embedding (Syntax.Type.Shape.unposition shape) (GradedKernel.readPositions shape)
      (GradedKernel.readPositions_measurable shape) equivariant _ finite,
    refresh_finRange (Syntax.Type.Shape.size shape) (fun place => family (Syntax.Type.Shape.unposition shape place)) input
      (fun place => finite (Syntax.Type.Shape.unposition shape place)),
    GradedKernel.product_flat]

end Refresh

end RePPL.Ch.Carrier.Kernel.Refresh
