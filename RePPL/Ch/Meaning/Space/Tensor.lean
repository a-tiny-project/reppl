module

public import RePPL.Ch.Meaning.Space.Atoms
public import Probability.QuasiBorel.Measurable.Countable
public import Probability.QuasiBorel.SFinite.Probability.Sequence
public import Probability.QuasiBorel.SFinite.Sequence.Rows
public import RePPL.Ch.Syntax.Type.Position
public import Probability.QuasiBorel.SFinite.Scale
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# Mapping code over a tensor

`vmap` runs its body once per index of a shape, at that index's entry of the
tensor, and independently of every other index. Its law at an environment is
the product of the body's laws at the entries, and the results come back as a
tensor.

The product is the kernel semantics' product: Probability's finite product of
laws at the code's grade over the shape's row-major positions, read back as a
table over its indices (`Laws.product_flat`). A shape with no extents has one
index, so its product is the body's law there (`Laws.product_nil`), and a shape
with a head extent is the product over the head of the products over its rows
(`Laws.product_cons`). A tuple of entries
over a shape's indices is a tensor because a random index takes countably many
values and the entries' space selects by them.

Scaled factors scale the product by the product of their factors in
enumeration order (`Laws.product_scale`, from `Laws.sequence_scale` and the
binary `Laws.product_scale_left` and `Laws.product_scale_right`), and point
masses make the point mass at the table (`Laws.product_pure`).
-/

namespace RePPL.Ch.Meaning.Space.Tensor

open Probability Probability.QuasiBorel

namespace Laws

open Syntax.Type.Shape (size position unposition position_unposition unposition_position
  enumerate_positions)

variable {parameter domain codomain : Space SFinite.realSource}

/-- Push a law forward along a morphism at either grade. -/
@[trust_claim] noncomputable def map :
    (grade : Syntax.Type.Grade) →
      Hom domain codomain →
      Hom (Monad.laws grade domain) (Monad.laws grade codomain)
  | .prob, function => Probability.map function
  | .sfin, function => SFinite.map function

/-- Sample finitely many laws of one parameter independently at either grade,
and collect their results into a tuple. -/
@[trust_claim] noncomputable def finProduct :
    (grade : Syntax.Type.Grade) →
      (count : Nat) →
      (Fin count → Hom parameter (Monad.laws grade domain)) →
      Hom parameter (Monad.laws grade (Space.pi fun _ : Fin count => domain))
  | .prob, count, family => Probability.sequence count family
  | .sfin, count, family => SFinite.sequence count family

/-- Read a table over a head extent of tables over the rest of a shape as a
table over the shape's indices. -/
@[trust_claim] def reindex (extent : Nat) (rest : Syntax.Type.Shape)
    (domain : Space SFinite.realSource) :
    Hom (Space.pi fun _ : Fin extent => Space.pi fun _ : Syntax.Type.Shape.Index rest => domain)
      (Space.pi fun _ : Syntax.Type.Shape.Index (extent :: rest) => domain) :=
  Space.tuple fun index : Fin extent × Syntax.Type.Shape.Index rest =>
    Hom.comp (Space.project _ index.2) (Space.project _ index.1)

/-- Read a tuple over a shape's positions as a table over its indices. -/
@[trust_claim] def readPositions (shape : Syntax.Type.Shape) (domain : Space SFinite.realSource) :
    Hom (Space.pi fun _ : Fin (size shape) => domain)
      (Space.pi fun _ : Syntax.Type.Shape.Index shape => domain) :=
  Space.tuple fun index => Space.project _ (position shape index)

/-- The product of one law per index of a shape: the finite product over the
shape's row-major positions, read back as a table over its indices, as the
kernel product is. -/
@[trust_claim] noncomputable def product (grade : Syntax.Type.Grade) (shape : Syntax.Type.Shape)
    (family : Syntax.Type.Shape.Index shape → Hom parameter (Monad.laws grade domain)) :
    Hom parameter (Monad.laws grade (Space.pi fun _ : Syntax.Type.Shape.Index shape => domain)) :=
  Hom.comp (map grade (readPositions shape domain))
    (finProduct grade (size shape) fun place => family (unposition shape place))

/-- Two finite products agree at two parameters when their factors agree there. -/
@[trust_claim] theorem finProduct_congr_at {other : Space SFinite.realSource}
    (grade : Syntax.Type.Grade) (count : Nat)
    (left : Fin count → Hom parameter (Monad.laws grade domain))
    (right : Fin count → Hom other (Monad.laws grade domain)) {leftPoint : parameter.Carrier}
    {rightPoint : other.Carrier} (equal : ∀ index, left index leftPoint = right index rightPoint) :
    finProduct grade count left leftPoint = finProduct grade count right rightPoint := by
  cases grade
  · exact Probability.sequence_congr_at count left right equal
  · exact SFinite.sequence_congr_at count left right equal

/-- Two shape products agree at two parameters when their factors agree there. -/
@[trust_claim] theorem product_congr_at {other : Space SFinite.realSource}
    (grade : Syntax.Type.Grade) (shape : Syntax.Type.Shape)
    (left : Syntax.Type.Shape.Index shape → Hom parameter (Monad.laws grade domain))
    (right : Syntax.Type.Shape.Index shape → Hom other (Monad.laws grade domain))
    {leftPoint : parameter.Carrier} {rightPoint : other.Carrier}
    (equal : ∀ index, left index leftPoint = right index rightPoint) :
    product grade shape left leftPoint = product grade shape right rightPoint :=
  congrArg (map grade (readPositions shape domain)).toFun
    (finProduct_congr_at grade (size shape) _ _ fun place => equal (unposition shape place))

/-- A product over a shape's indices is the finite product over its row-major
positions, read back as a table over its indices. -/
@[trust_claim] theorem product_flat (grade : Syntax.Type.Grade) (shape : Syntax.Type.Shape)
    (family : Syntax.Type.Shape.Index shape → Hom parameter (Monad.laws grade domain))
    (point : parameter.Carrier) :
    product grade shape family point =
      map grade (readPositions shape domain)
        (finProduct grade (size shape) (fun place => family (unposition shape place)) point) :=
  rfl

attribute [irreducible] product

/-- Mapping twice maps the composite, at either grade. -/
@[trust_claim] theorem map_comp_apply {first second third : Space SFinite.realSource}
    (grade : Syntax.Type.Grade) (after : Hom second third) (before : Hom first second)
    (law : (Monad.laws grade first).Carrier) :
    map grade after (map grade before law) = map grade (Hom.comp after before) law := by
  cases grade
  · exact (congrArg (fun morphism => morphism law) (Probability.map_comp after before)).symm
  · exact SFinite.map_comp_apply after before law

/-- A finite product of one law is that law as a tuple of one entry. -/
@[trust_claim] theorem finProduct_one (grade : Syntax.Type.Grade)
    (family : Fin 1 → Hom parameter (Monad.laws grade domain)) (point : parameter.Carrier) :
    finProduct grade 1 family point =
      map grade (Space.tuple fun _ : Fin 1 => Hom.identity domain) (family 0 point) := by
  cases grade
  · exact Probability.sequence_one family point
  · exact SFinite.sequence_one family point

/-- Pushing every factor forward pushes a finite product forward coordinatewise. -/
@[trust_claim] theorem finProduct_map (grade : Syntax.Type.Grade) (function : Hom domain codomain)
    (count : Nat) (family : Fin count → Hom parameter (Monad.laws grade domain))
    (point : parameter.Carrier) :
    finProduct grade count (fun index => Hom.comp (map grade function) (family index)) point =
      map grade (SFinite.mapEach count function) (finProduct grade count family point) := by
  cases grade
  · exact Probability.sequence_map function count family point
  · exact SFinite.sequence_map function count family point

/-- A finite product over `columns * rows` is the product of its row products. -/
@[trust_claim] theorem finProduct_rows (grade : Syntax.Type.Grade) (columns rows : Nat)
    (family : Fin (columns * rows) → Hom parameter (Monad.laws grade domain))
    (point : parameter.Carrier) :
    finProduct grade (columns * rows) family point =
      map grade (SFinite.flatten domain columns rows)
        (finProduct grade rows
          (fun row => finProduct grade columns fun column =>
            family ⟨_, SFinite.position_lt row column⟩) point) := by
  cases grade
  · exact Probability.sequence_rows columns rows family point
  · exact SFinite.sequence_rows columns rows family point

/-- A product over a shape's indices of a family read at positions is the finite
product of the family, read back as a table over the indices. -/
@[trust_claim] theorem product_positions (grade : Syntax.Type.Grade) (shape : Syntax.Type.Shape)
    (family : Fin (size shape) → Hom parameter (Monad.laws grade domain))
    (point : parameter.Carrier) :
    product grade shape (fun index => family (position shape index)) point =
      map grade (readPositions shape domain) (finProduct grade (size shape) family point) :=
  (product_flat grade shape _ point).trans <| congrArg (map grade (readPositions shape domain)).toFun
    (finProduct_congr_at grade (size shape) _ _ fun place =>
      congrArg (fun place => family place point) (position_unposition shape place))

/-- A product over the empty shape is its one factor, read as a table. -/
@[trust_claim] theorem product_nil (grade : Syntax.Type.Grade)
    (family : Syntax.Type.Shape.Index [] → Hom parameter (Monad.laws grade domain))
    (point : parameter.Carrier) :
    product grade [] family point =
      map grade (Space.tuple fun _ : Unit => Hom.identity domain) (family () point) := by
  rw [product_flat]
  change map grade (readPositions [] domain) (finProduct grade 1 (fun _ => family ()) point) = _
  have single : Hom.comp (readPositions [] domain)
        (Space.tuple fun _ : Fin 1 => Hom.identity domain) =
      Space.tuple fun _ : Unit => Hom.identity domain :=
    Hom.ext fun _ => rfl
  rw [finProduct_one]
  erw [map_comp_apply, single]

private theorem rows_positions (grade : Syntax.Type.Grade) (extent : Nat) :
    (rest : Syntax.Type.Shape) →
      (family : Fin (size (extent :: rest)) → Hom parameter (Monad.laws grade domain)) →
      (point : parameter.Carrier) →
      map grade (reindex extent rest domain)
          (finProduct grade extent (fun coordinate => product grade rest fun index =>
            family (position (extent :: rest) (coordinate, index))) point) =
        map grade (readPositions (extent :: rest) domain)
          (finProduct grade (size (extent :: rest)) family point)
  | [], family, point => by
      change map grade (reindex extent [] domain)
          (finProduct grade extent (fun coordinate => product grade [] fun _ => family coordinate)
            point) =
        map grade (readPositions [extent] domain) (finProduct grade extent family point)
      rw [finProduct_congr_at grade extent _
          (fun coordinate => Hom.comp (map grade (Space.tuple fun _ : Unit => Hom.identity domain))
            (family coordinate))
          fun coordinate => product_nil grade _ point]
      have square : Hom.comp (reindex extent [] domain)
            (SFinite.mapEach extent (Space.tuple fun _ : Unit => Hom.identity domain)) =
          readPositions [extent] domain :=
        Hom.ext fun _ => rfl
      erw [finProduct_map, map_comp_apply, square]
      rfl
  | next :: rest, family, point => by
      change map grade (reindex extent (next :: rest) domain)
          (finProduct grade extent (fun coordinate => product grade (next :: rest) fun index =>
            family ⟨_, SFinite.position_lt coordinate (position (next :: rest) index)⟩) point) =
        map grade (readPositions (extent :: next :: rest) domain)
          (finProduct grade (size (next :: rest) * extent) family point)
      rw [finProduct_congr_at grade extent
          (fun coordinate => product grade (next :: rest) fun index =>
            family ⟨_, SFinite.position_lt coordinate (position (next :: rest) index)⟩)
          (fun coordinate => Hom.comp (map grade (readPositions (next :: rest) domain))
            (finProduct grade (size (next :: rest)) fun column =>
              family ⟨_, SFinite.position_lt coordinate column⟩))
          fun coordinate => product_positions grade (next :: rest)
            (fun column => family ⟨_, SFinite.position_lt coordinate column⟩) point,
        finProduct_map, finProduct_rows grade (size (next :: rest)) extent family point,
        map_comp_apply]
      erw [map_comp_apply]
      have square : Hom.comp (reindex extent (next :: rest) domain)
            (SFinite.mapEach extent (readPositions (next :: rest) domain)) =
          Hom.comp (readPositions (extent :: next :: rest) domain)
            (SFinite.flatten domain (size (next :: rest)) extent) :=
        Hom.ext fun table => funext fun index =>
          (SFinite.flatten_apply (size (next :: rest)) extent table index.1
            (position (next :: rest) index.2) (position (extent :: next :: rest) index) rfl).symm
      erw [square]
      rfl

/-- A product over a shape is the product over its head extent of the products
over its rows, read as one table. -/
@[trust_claim] theorem product_cons (grade : Syntax.Type.Grade) (extent : Nat)
    (rest : Syntax.Type.Shape)
    (family : Syntax.Type.Shape.Index (extent :: rest) → Hom parameter (Monad.laws grade domain))
    (point : parameter.Carrier) :
    product grade (extent :: rest) family point =
      map grade (reindex extent rest domain)
        (finProduct grade extent
          (fun coordinate => product grade rest fun index => family (coordinate, index)) point) :=
  (product_flat grade (extent :: rest) family point).trans <|
    (rows_positions grade extent rest (fun place => family (unposition (extent :: rest) place))
      point).symm.trans
    (congrArg (map grade (reindex extent rest domain)).toFun
      (finProduct_congr_at grade extent _ _ fun coordinate =>
        product_congr_at grade rest _ _ fun index =>
          congrArg (fun index => family index point)
            (unposition_position (extent :: rest) (coordinate, index))))

/-- A scaled left factor scales the product. -/
@[trust_claim] theorem product_scale_left
    {left right : Space SFinite.realSource} (factor : Real.ENNReal) (first : SFinite.Law left)
    (second : SFinite.Law right) :
    SFinite.product left right (SFinite.scale left (factor, first), second) =
      SFinite.scale (Space.product left right)
        (factor, SFinite.product left right (first, second)) := by
  rw [SFinite.product_apply, SFinite.product_apply, SFinite.scale_bind]

/-- A scaled right factor scales the product. -/
@[trust_claim] theorem product_scale_right
    {left right : Space SFinite.realSource} (first : SFinite.Law left) (factor : Real.ENNReal)
    (second : SFinite.Law right) :
    SFinite.product left right (first, SFinite.scale right (factor, second)) =
      SFinite.scale (Space.product left right)
        (factor, SFinite.product left right (first, second)) := by
  rw [← SFinite.product_swap, product_scale_left, SFinite.scale_natural,
    SFinite.product_swap]

/-- Independent scaled factors scale the tuple by the product of their factors. -/
@[trust_claim] theorem sequence_scale
    {domain space : Space SFinite.realSource} :
    (count : Nat) →
      (family laws : Fin count → Hom domain (SFinite.object space)) →
      (factor : Fin count → Real.ENNReal) →
      (point : domain.Carrier) →
      (∀ index, family index point = SFinite.scale space (factor index, laws index point)) →
      SFinite.sequence count family point =
        SFinite.scale (Space.pi fun _ : Fin count => space)
          ((List.finRange count).foldr (fun index total => Real.ENNReal.mul (factor index) total)
              Real.ENNReal.one,
            SFinite.sequence count laws point)
  | 0, _, _, _, _, _ => by
      rw [SFinite.sequence_zero, SFinite.sequence_zero, List.finRange_zero]
      exact (SFinite.scale_one _).symm
  | count + 1, family, laws, factor, point, each => by
      rw [SFinite.sequence_succ, SFinite.sequence_succ, each 0,
          sequence_scale count (fun index => family index.succ) (fun index => laws index.succ)
            (fun index => factor index.succ) point (fun index => each index.succ),
          product_scale_left, product_scale_right,
          SFinite.scale_scale, SFinite.scale_natural, List.finRange_succ, List.foldr_cons,
          List.foldr_map] <;> rfl

/-- Scaled lanes scale a shaped product by the product of their factors, in
enumeration order: one factor at shape `[]`, none at a zero extent. -/
@[trust_claim] theorem product_scale
    {parameter domain : Space SFinite.realSource} (shape : Syntax.Type.Shape)
    (family laws : Syntax.Type.Shape.Index shape → Hom parameter (SFinite.object domain))
    (factor : Syntax.Type.Shape.Index shape → Real.ENNReal) (point : parameter.Carrier)
    (each : ∀ index, family index point = SFinite.scale domain (factor index, laws index point)) :
    product .sfin shape family point =
      SFinite.scale (Space.pi fun _ : Syntax.Type.Shape.Index shape => domain)
        (Syntax.Type.Shape.fold Real.ENNReal.mul Real.ENNReal.one factor,
          product .sfin shape laws point) := by
  rw [product_flat, product_flat]
  change SFinite.map (readPositions shape domain)
      (SFinite.sequence (size shape) (fun place => family (unposition shape place)) point) =
    SFinite.scale _ (_, SFinite.map (readPositions shape domain)
      (SFinite.sequence (size shape) (fun place => laws (unposition shape place)) point))
  rw [sequence_scale (size shape) _ (fun place => laws (unposition shape place))
      (fun place => factor (unposition shape place)) point
      (fun place => each (unposition shape place)),
    SFinite.scale_natural]
  refine congrArg (fun weight => SFinite.scale _ (weight, _)) ?_
  show _ = (Syntax.Type.Shape.enumerate shape).foldr
    (fun index total => Real.ENNReal.mul (factor index) total) Real.ENNReal.one
  rw [enumerate_positions, ← show (List.finRange (size shape)).map (unposition shape) =
      List.ofFn (unposition shape) from List.map_ofFn, List.foldr_map]
  rfl

/-- Point masses sampled independently are the point mass at the tuple. -/
@[trust_claim] theorem sequence_pure {domain space : Space SFinite.realSource} :
    (count : Nat) → (family : Fin count → Hom domain space) → (point : domain.Carrier) →
      SFinite.sequence count (fun index => Hom.comp (SFinite.unit space) (family index)) point =
        SFinite.pure (Space.pi fun _ : Fin count => space) (fun index => family index point)
  | 0, _, _ => by
      rw [SFinite.sequence_zero]
      exact congrArg (SFinite.pure _) (funext fun index => index.elim0)
  | count + 1, family, point => by
      rw [SFinite.sequence_succ]
      erw [sequence_pure count (fun index => family index.succ) point, SFinite.product_pure,
        SFinite.map_pure]
      exact congrArg (SFinite.pure _) (funext fun index => by
        refine Fin.cases ?_ (fun _ => ?_) index <;> rfl)

/-- Point masses over a shape's indices make the point mass at the table. -/
@[trust_claim] theorem product_pure {parameter domain : Space SFinite.realSource}
    (shape : Syntax.Type.Shape)
    (family : Syntax.Type.Shape.Index shape → Hom parameter domain) (point : parameter.Carrier) :
    product .sfin shape (fun index => Hom.comp (SFinite.unit domain) (family index)) point =
      SFinite.pure (Space.pi fun _ : Syntax.Type.Shape.Index shape => domain)
        (fun index => family index point) := by
  rw [product_flat]
  change SFinite.map (readPositions shape domain)
      (SFinite.sequence (size shape)
        (fun place => Hom.comp (SFinite.unit domain) (family (unposition shape place))) point) = _
  erw [sequence_pure (size shape) (fun place => family (unposition shape place)) point,
    SFinite.map_pure]
  exact congrArg (SFinite.pure _) (funext fun index =>
    congrArg (fun index => family index point) (unposition_position shape index))

end Laws

/-- A tuple of entries over a shape's indices, read as a tensor. -/
@[trust_claim] noncomputable def ofEntries (shape : Syntax.Type.Shape) (result : Syntax.Type.Ty) :
    Hom (Space.pi fun _ : Syntax.Type.Shape.Index shape => Types.space result)
      (Types.space (.tensor shape result)) :=
  Space.piToExponential Measure.Real.borel (Measure.Space.discrete (Syntax.Type.Shape.Index shape))
    (Types.space result)
    (Space.selects_of_nonempty ⟨Atoms.indexCode shape, Atoms.indexCode_injective shape⟩
      (fun _ => Measure.Space.discrete_measurable _) ⟨Real.Construction.Dedekind.zero⟩
      (Types.space result))

/-- The body of a `vmap` read at one index's entry of the tensor. -/
@[trust_claim] noncomputable def vmapFactor {context : Syntax.Core.Ctx} {shape : Syntax.Type.Shape}
    {argument result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (values : Hom (Types.environment context) (Types.space (.tensor shape argument)))
    (body : Hom (Types.environment (argument :: context)) (Monad.laws grade (Types.space result)))
    (index : Syntax.Type.Shape.Index shape) :
    Hom (Types.environment context) (Monad.laws grade (Types.space result)) :=
  Hom.comp body
    (Space.pair
      (Hom.comp (Space.evaluate _ _)
        (Space.pair values (Hom.constant _ (Types.space (.index shape)) index)))
      (Hom.identity _))

/-- The law a `vmap` draws: at each environment, the product over the shape's
indices of the body's laws at the tensor's entries, read as a tensor. -/
@[trust_claim] noncomputable def vmapValue {context : Syntax.Core.Ctx} {shape : Syntax.Type.Shape}
    {argument result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (values : Hom (Types.environment context) (Types.space (.tensor shape argument)))
    (body : Hom (Types.environment (argument :: context)) (Monad.laws grade (Types.space result))) :
    Hom (Types.environment context) (Monad.laws grade (Types.space (.tensor shape result))) :=
  Hom.comp (Laws.map grade (ofEntries shape result))
    (Laws.product grade shape (vmapFactor values body))

/-- At one environment, a `vmap` reads the body at each entry of the tensor
there. -/
@[trust_claim] theorem vmapValue_apply {context : Syntax.Core.Ctx} {shape : Syntax.Type.Shape}
    {argument result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (values : Hom (Types.environment context) (Types.space (.tensor shape argument)))
    (body : Hom (Types.environment (argument :: context)) (Monad.laws grade (Types.space result)))
    (input : (Types.environment context).Carrier) :
    vmapValue values body input =
      Laws.map grade (ofEntries shape result)
        (Laws.product grade shape (vmapFactor values body) input) :=
  rfl

/-- Two `vmap`s agree at two environments when their tensors agree there and
their bodies agree at every entry paired with those environments. -/
@[trust_claim] theorem vmapValue_congr_at {context other : Syntax.Core.Ctx}
    {shape : Syntax.Type.Shape} {argument result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (leftValues : Hom (Types.environment context) (Types.space (.tensor shape argument)))
    (rightValues : Hom (Types.environment other) (Types.space (.tensor shape argument)))
    (left : Hom (Types.environment (argument :: context)) (Monad.laws grade (Types.space result)))
    (right : Hom (Types.environment (argument :: other)) (Monad.laws grade (Types.space result)))
    {leftInput : (Types.environment context).Carrier}
    {rightInput : (Types.environment other).Carrier}
    (valuesEqual : leftValues leftInput = rightValues rightInput)
    (equal : ∀ point : (Types.space argument).Carrier,
      left (point, leftInput) = right (point, rightInput)) :
    vmapValue leftValues left leftInput = vmapValue rightValues right rightInput :=
  congrArg (Laws.map grade (ofEntries shape result)).toFun (Laws.product_congr_at grade shape _ _
      fun index => by
        show left (leftValues leftInput index, leftInput) =
          right (rightValues rightInput index, rightInput)
        rw [valuesEqual]
        exact equal _)

end RePPL.Ch.Meaning.Space.Tensor
