module

public import RePPL.Choir.Semantics
public import RePPL.Ch.Meaning.Space.Values
public import RePPL.Ch.Meaning.Space.Data
public import RePPL.Ch.Meaning.FirstOrder.List
meta import Trust.Claim
public import RePPL.Ch.Syntax.Type.Fold

@[expose] public section

/-! A law semantics of the `church` dialect, on arbitrary modules.

`RePPL/Choir/Semantics.lean` gives a module a finite table, which covers the
programs whose draws are read only by threshold. This module gives a module the
law the higher-order semantics gives its source: a morphism of quasi-Borel
spaces from the environment of its live levels to s-finite laws over its
result. Every operation is read through the combinator `HigherOrder.denote`
uses for the source constructor that lowers to it, so a uniform draw is
Lebesgue measure on the unit interval and any real function of it is in
reach.

The store is typed. At each point of a region the live levels form a list of
slots, newest first, and the environment is the product of their spaces in
that order, which is `HigherOrder.environment` of the slots' types. An
operand is read through the newest slot of its level, after a decidable check
that the slot holds the type the operation reads, so a module that reads a
level at a type it does not hold has no law. A slot also remembers the natural
a `church.natural` wrote there, because `church.index` reads its coordinates
as constants: an index out of a zero-extent shape has no value to fall back
on, so a coordinate the module does not fix has no law either.

Each operation takes the level `next` and its regions number from `next + 1`,
exactly as in the finite semantics, and `Op.levels` says where the next
operation starts.
-/

set_option autoImplicit false

namespace RePPL.Choir

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.Space.Operations RePPL.Ch.Meaning.Space.Values RePPL.Ch.Meaning.Space.Atoms RePPL.Ch.Meaning.Space.Primitive RePPL.Ch.Meaning.Space.Tensor RePPL.Ch.Meaning.Space.Types
open Probability Probability.Discrete

namespace Law

/-! ### Slots -/

/-- One live level: where it is, the type of its value, and the natural a
`church.natural` wrote there. -/
structure Slot where
  level : Nat
  ty : Ty
  natural : Option Nat

/-- The live levels at a point of a region, newest first. -/
abbrev Slots : Type := List Slot

/-- The context of the slots' types, newest first. -/
def context (slots : Slots) : Ctx := slots.map Slot.ty

/-- The type and variable of a level's newest slot. -/
def entry : (slots : Slots) → Nat → Option ((ty : Ty) × Var (context slots) ty)
  | [], _ => none
  | slot :: rest, level =>
      if level = slot.level then some ⟨slot.ty, .head⟩
      else (entry rest level).map fun found => ⟨found.1, .tail found.2⟩

/-- A level's variable, when its newest slot holds the type asked for. -/
def find (slots : Slots) (level : Nat) (ty : Ty) : Option (Var (context slots) ty) :=
  (entry slots level).bind fun found => if same : found.1 = ty then some (same ▸ found.2) else none

/-- The natural a level's newest slot holds as a constant. -/
def natural (slots : Slots) (level : Nat) : Option Nat :=
  ((slots.find? fun slot => slot.level == level).bind Slot.natural)

/-- A level read at a type, as a morphism out of the environment. -/
noncomputable def read (slots : Slots) (level : Nat) (ty : Ty) :
    Option (QuasiBorel.Hom (environment (context slots)) (space ty)) :=
  (find slots level ty).map lookup

/-- A morphism read at the type an operation declares, when that is the type it
has. -/
def declared {domain : QuasiBorel.Space randomSource} {source target : Ty}
    (value : QuasiBorel.Hom domain (space source)) :
    Option (QuasiBorel.Hom domain (space target)) :=
  if same : source = target then some (same ▸ value) else none

/-- The natural a `church.natural` writes, as the finite semantics reads it. -/
def naturalOf (attributes : List (String × Dialect.Attr)) : Option Nat :=
  ((Dialect.Read.attribute? attributes "value").bind Dialect.Attr.int?).bind fun value =>
    if 0 ≤ value then some value.toNat else none

/-- The natural an operation writes as a constant: a `church.natural`'s. -/
def Slot.natural? : Dialect.Op → Option Nat
  | .mk .natural [] .nat attributes [] => naturalOf attributes
  | _ => none

/-- The slot an operation fills at `next`. Its type is the type the operation
declares, so a value read through it needs no cast. -/
def Slot.of (next : Nat) (op : Dialect.Op) : Slot := ⟨next, op.result, Slot.natural? op⟩

/-! ### Points of attributes -/

/-- A scalar literal's point, read from its attributes as the finite semantics
reads it, through the analytic base. -/
noncomputable def scalarPointAlgebra :
    TyFold.Algebra (fun ty => Dialect.Attr → Option (space ty).Carrier) (fun _ => Unit)
      (fun _ => Unit) where
  unit := fun _ => none
  bool := Dialect.Attr.bool?
  atom := fun _ => none
  nat := fun attr => attr.int?.bind fun value => if 0 ≤ value then some value.toNat else none
  real := fun d attr =>
    attr.rational?.bind fun value =>
      if holds : d.HoldsRat value = true then
        some (literalPoint (LiteralForm.real (place := .entry) d) ⟨value, holds⟩)
      else none
  index := fun shape attr =>
    match attr with
    | .array items => Dialect.Read.readCoordinates shape items
    | _ => none
  product := fun _ _ left right attr =>
    match attr with
    | .array [first, second] => (left first).bind fun a => (right second).map fun b => (a, b)
    | _ => none
  sum := fun _ _ _ _ _ => none
  arrow := fun _ _ _ _ _ => none
  tensor := fun shape _ element attr => (Dialect.Read.readTensorWith element shape attr).map ofIndex
  thunk := fun _ _ _ _ => none
  data := fun _ _ _ _ _ => none
  fieldsNil := ()
  fieldsCons := fun _ _ _ _ => ()
  listNil := ()
  listCons := fun _ _ _ _ => ()

noncomputable def scalarPoint (ty : Ty) : Dialect.Attr → Option (space ty).Carrier :=
  TyFold.walk scalarPointAlgebra ty

noncomputable def scalarPointFields {children : Children} (fields : Fields children) : Unit :=
  TyFold.walkFields scalarPointAlgebra fields

noncomputable def scalarPointFieldList {ctors : List (List Nat)} (fields : FieldList ctors) :
    Unit :=
  TyFold.walkList scalarPointAlgebra fields

theorem scalarPoint_nat (attr : Dialect.Attr) :
    scalarPoint .nat attr =
      (attr.int?.bind fun value => if 0 ≤ value then some value.toNat else none) :=
  rfl

theorem scalarPoint_real (d : Domain) (attr : Dialect.Attr) :
    scalarPoint (.real d) attr =
      (attr.rational?.bind fun value =>
        if holds : d.HoldsRat value = true then
          some (literalPoint (LiteralForm.real (place := .entry) d) ⟨value, holds⟩)
        else none) :=
  rfl

theorem scalarPoint_product (left right : Ty) (attr : Dialect.Attr) :
    scalarPoint (.product left right) attr =
      (match attr with
      | .array [first, second] =>
          (scalarPoint left first).bind fun a => (scalarPoint right second).map fun b => (a, b)
      | _ => none) :=
  rfl

theorem scalarPoint_tensor (shape : Shape) (element : Ty) (attr : Dialect.Attr) :
    scalarPoint (.tensor shape element) attr =
      (Dialect.Read.readTensorWith (scalarPoint element) shape attr).map ofIndex :=
  rfl

run_meta FoldStep.addTyFoldUnfolding ``scalarPoint ``scalarPointFields ``scalarPointFieldList `RePPL.Ch.Syntax.Type.Fold.TyFold

/-- Read finite tensor axes through each entry's QBS point. -/
noncomputable def tensorPoint (element : Ty) :
    (shape : Shape) → Dialect.Attr → Option (Shape.Index shape → (space element).Carrier) :=
  Dialect.Read.readTensorWith (scalarPoint element)

/-- An index whose coordinates are constants below their extents. -/
def indexPoint (slots : Slots) : List Nat → (shape : Shape) → Option (Shape.Index shape)
  | [], [] => some ()
  | level :: levels, extent :: rest =>
      (natural slots level).bind fun coordinate =>
        if below : coordinate < extent then
          (indexPoint slots levels rest).map fun tail => (⟨coordinate, below⟩, tail)
        else none
  | _, _ => none

/-! ### Scalar operations

A mnemonic names a family, and the carrier picks the member: `real_add` at
positive operands is `positiveAdd`. The operand types come from the slots. -/

noncomputable def unaryLaw (slots : Slots) (mnemonic : Dialect.Mnemonic) (child : Nat)
    (result : Ty) : Option (QuasiBorel.Hom (environment (context slots)) (space result)) :=
  (entry slots child).bind fun found =>
    (Dialect.Law.unaryOf mnemonic found.1 result).bind fun op =>
      (read slots child found.1).map fun value => QuasiBorel.Hom.comp (unaryValue op) value

/-- A scalar operation of two operands. -/
noncomputable def binaryLaw (slots : Slots) (mnemonic : Dialect.Mnemonic) (left right : Nat)
    (result : Ty) : Option (QuasiBorel.Hom (environment (context slots)) (space result)) :=
  (entry slots left).bind fun first =>
    (entry slots right).bind fun second =>
      (Dialect.Law.binaryOf mnemonic first.1 second.1 result).bind fun op =>
        (read slots left first.1).bind fun leftValue =>
          (read slots right second.1).map fun rightValue =>
            QuasiBorel.Hom.comp (binaryValue op) (QuasiBorel.Space.pair leftValue rightValue)

/-- Checked arithmetic reads each rank-one extent and preserves its declared result. -/
noncomputable def indexLaw (slots : Slots) (op : IndexArith) (left right : Nat) (result : Ty) :
    Option (QuasiBorel.Hom (environment (context slots)) (space result)) :=
  (entry slots left).bind fun first =>
    (entry slots right).bind fun second =>
      match first.1, second.1 with
      | .index [n], .index [m] =>
          (read slots left (.index [n])).bind fun a =>
            (read slots right (.index [m])).bind fun b =>
              declared (QuasiBorel.Hom.comp (indexArith op) (QuasiBorel.Space.pair a b))
      | _, _ => none

structure ReductionType where
  scalar : Option Domain := none
  tensor : Option (Shape × Domain) := none

def reductionTypeAlgebra :
    TyFold.Lazy.Algebra (fun _ => ReductionType) (fun _ => Unit) (fun _ => Unit) where
  unit := {}
  bool := {}
  atom := {}
  nat := {}
  real := fun domain => { scalar := some domain }
  index := fun _ => {}
  product := fun _ _ _ _ => {}
  sum := fun _ _ _ _ => {}
  arrow := fun _ _ _ _ => {}
  tensor := fun shape _ element =>
    { tensor := (element ()).scalar.map fun domain => (shape, domain) }
  thunk := fun _ _ _ => {}
  data := fun _ _ _ _ => {}
  fieldsNil := ()
  fieldsCons := fun _ _ _ _ => ()
  listNil := ()
  listCons := fun _ _ _ _ => ()

def reductionType (ty : Ty) : ReductionType := TyFold.Lazy.walk reductionTypeAlgebra ty

theorem reductionType_tensor_real (shape : Shape) (domain : Domain) :
    (reductionType (.tensor shape (.real domain))).tensor = some (shape, domain) :=
  rfl

def reductionTypeSoundAlgebra :
    TyFold.Algebra
      (fun ty =>
        (∀ domain, (reductionType ty).scalar = some domain → ty = .real domain) ∧
          ∀ shape domain,
            (reductionType ty).tensor = some (shape, domain) → ty = .tensor shape (.real domain))
      (fun _ => True) (fun _ => True) where
  unit := by constructor <;> intros <;> contradiction
  bool := by constructor <;> intros <;> contradiction
  atom := by constructor <;> intros <;> contradiction
  nat := by constructor <;> intros <;> contradiction
  real := by
    intro domain
    constructor
    · intro other found
      change some domain = some other at found
      cases Option.some.inj found
      rfl
    · intros
      contradiction
  index := by
    intro shape
    constructor <;> intros <;> contradiction
  product := by
    intro left right first second
    constructor <;> intros <;> contradiction
  sum := by
    intro left right first second
    constructor <;> intros <;> contradiction
  arrow := by
    intro argument result first second
    constructor <;> intros <;> contradiction
  tensor := by
    intro shape element child
    constructor
    · intros
      contradiction
    · intro other domain found
      change ((reductionType element).scalar.map fun d => (shape, d)) = some (other, domain) at found
      obtain ⟨d, scalar, same⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact congrArg (Ty.tensor shape) (child.1 d scalar)
  thunk := by
    intro grade result child
    constructor <;> intros <;> contradiction
  data := by
    intro children fields sort child
    constructor <;> intros <;> contradiction
  fieldsNil := trivial
  fieldsCons := fun _ _ _ _ => trivial
  listNil := trivial
  listCons := fun _ _ _ _ => trivial

theorem reductionType_tensor_sound (ty : Ty) (shape : Shape) (domain : Domain)
    (found : (reductionType ty).tensor = some (shape, domain)) :
    ty = .tensor shape (.real domain) :=
  (TyFold.walk reductionTypeSoundAlgebra ty).2 shape domain found

/-- A reduction of a stored numeric tensor. -/
noncomputable def reduceLaw (slots : Slots) (op : Reduction) (tensor : Nat) (result : Ty) :
    Option (QuasiBorel.Hom (environment (context slots)) (space result)) :=
  (entry slots tensor).bind fun found =>
    (reductionType found.1).tensor.bind fun (shape, domain) =>
      if same : Ty.real domain = result then
        if row : Domain.numericRow domain = true then
          (read slots tensor (.tensor shape (.real domain))).map fun value =>
            same ▸ QuasiBorel.Hom.comp (reduce shape op (.real domain row)) value
        else none
      else none

noncomputable def dotGeneralLaw (slots : Slots) (lhs rhs : Nat) (result : Ty)
    (attributes : List (String × Dialect.Attr)) :
    Option (QuasiBorel.Hom (environment (context slots)) (space result)) :=
  match result with
  | .tensor outShape (.real d) =>
      if row : Domain.numericRow d = true then
        (Dialect.Read.dotGeneralSpec? attributes).bind fun spec =>
          (entry slots lhs).bind fun lhsFound =>
            (entry slots rhs).bind fun rhsFound =>
              match lhsFound.1, rhsFound.1 with
              | .tensor lhsShape (.real dL), .tensor rhsShape (.real dR) =>
                  if _same : dL = d ∧ dR = d then
                    if valid : spec.outputShape? lhsShape rhsShape = some outShape then
                      (read slots lhs (.tensor lhsShape (.real d))).bind fun lhsVal =>
                        (read slots rhs (.tensor rhsShape (.real d))).map fun rhsVal =>
                          QuasiBorel.Hom.comp (dotGeneral spec (.real d row) valid)
                            (QuasiBorel.Space.pair lhsVal rhsVal)
                    else none
                  else none
              | _, _ => none
      else none
  | _ => none

noncomputable def scatterAddLaw (slots : Slots) (baseLevel idxLevel updLevel : Nat) (result : Ty) :
    Option (QuasiBorel.Hom (environment (context slots)) (space result)) :=
  match result with
  | .tensor targetShape (.real d) =>
      if row : Domain.numericRow d = true then
        (read slots baseLevel (.tensor targetShape (.real d))).bind fun baseVal =>
          (entry slots idxLevel).bind fun idxFound =>
            match idxFound.1 with
            | .tensor updateShape (.index targetShape') =>
                if _sameShape : targetShape' = targetShape then
                  (read slots idxLevel (.tensor updateShape (.index targetShape))).bind fun idxVal =>
                    (read slots updLevel (.tensor updateShape (.real d))).map fun updVal =>
                      QuasiBorel.Hom.comp (scatterAdd (.real d row))
                        (QuasiBorel.Space.pair baseVal (QuasiBorel.Space.pair idxVal updVal))
                else none
            | _ => none
      else none
  | _ => none

/-! ### The deterministic layer

A value operation extends the environment by one value. A region under
`church.lam`, `church.tabulate` or `church.value_case` is a morphism out of its
block argument and the environment around it. -/

noncomputable def listAlgebra {parameter : QuasiBorel.Space randomSource} {element result : Ty}
    (initial : QuasiBorel.Hom parameter (space result))
    (step : QuasiBorel.Hom
      (QuasiBorel.Space.product (space element) (QuasiBorel.Space.product (space result) parameter))
      (space result)) :
    QuasiBorel.Hom parameter
      (space (Ty.algebra (Syntax.List.Declaration.fields element) [result])) :=
  QuasiBorel.Space.curry (QuasiBorel.Hom.comp
    (QuasiBorel.Space.uncurry (QuasiBorel.Space.copair
      (QuasiBorel.Space.curry (QuasiBorel.Hom.comp initial (QuasiBorel.Space.second _ _)))
      (QuasiBorel.Space.curry (QuasiBorel.Hom.comp step
        (QuasiBorel.Space.pair
          (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.first _ _))
          (QuasiBorel.Space.pair
            (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _) (QuasiBorel.Space.first _ _))
            (QuasiBorel.Space.second _ _)))))))
    (QuasiBorel.Space.swap _ _))

noncomputable def listFoldValue {parameter : QuasiBorel.Space randomSource} {element result : Ty}
    (initial : QuasiBorel.Hom parameter (space result))
    (step : QuasiBorel.Hom
      (QuasiBorel.Space.product (space element) (QuasiBorel.Space.product (space result) parameter))
      (space result)) :
    QuasiBorel.Hom (QuasiBorel.Space.product (space (.list element)) parameter) (space result) :=
  QuasiBorel.Hom.comp (Meaning.Space.Data.fold (Syntax.List.Declaration.fields element) [result] 0)
    (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
      (QuasiBorel.Hom.comp (listAlgebra initial step) (QuasiBorel.Space.second _ _)))

theorem listFoldValue_apply {parameter : QuasiBorel.Space randomSource} {element result : Ty}
    (initial : QuasiBorel.Hom parameter (space result))
    (step : QuasiBorel.Hom
      (QuasiBorel.Space.product (space element) (QuasiBorel.Space.product (space result) parameter))
      (space result))
    (values : (space (.list element)).Carrier) (point : parameter.Carrier) :
    listFoldValue initial step (values, point) =
      (Meaning.FirstOrder.List.decode values).foldr (fun head tail => step (head, (tail, point)))
        (initial point) := by
  let function : (space (.arrow element (.arrow result result))).Carrier := QuasiBorel.Space.curry
    (QuasiBorel.Hom.comp step
      (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
        (QuasiBorel.Space.pair (QuasiBorel.Space.second _ _) (QuasiBorel.Hom.constant _ _ point))))
  have algebraAt : listAlgebra initial step point =
      Meaning.FirstOrder.List.algebra function (initial point) := by
    apply QuasiBorel.Hom.ext
    intro layer
    cases layer <;> rfl
  change Meaning.Space.Data.fold (Syntax.List.Declaration.fields element) [result] 0
    (values, listAlgebra initial step point) = _
  rw [algebraAt]
  exact Meaning.FirstOrder.List.fold_decode function (initial point) values

noncomputable def emptyLawAlgebra (slots : Slots) :
    TyFold.Lazy.Algebra (fun ty => Option (QuasiBorel.Hom (environment (context slots)) (space ty)))
      (fun _ => Unit) (fun _ => Unit) where
  unit := none
  bool := none
  atom := none
  nat := none
  real := fun _ => none
  index := fun _ => none
  product := fun _ _ _ _ => none
  sum := fun _ _ _ _ => none
  arrow := fun _ _ _ _ => none
  tensor := fun _ _ _ => none
  thunk := fun _ _ _ => none
  data := fun _ _ _ _ => none
  fieldsNil := ()
  fieldsCons := fun _ _ _ _ => ()
  listNil := ()
  listCons := fun _ _ _ _ => ()

noncomputable def fixedLawAlgebra (slots : Slots) (result : Ty) :
    TyFold.Lazy.Algebra
      (fun _ => Option (QuasiBorel.Hom (environment (context slots)) (space result)))
      (fun _ => Unit) (fun _ => Unit) where
  unit := none
  bool := none
  atom := none
  nat := none
  real := fun _ => none
  index := fun _ => none
  product := fun _ _ _ _ => none
  sum := fun _ _ _ _ => none
  arrow := fun _ _ _ _ => none
  tensor := fun _ _ _ => none
  thunk := fun _ _ _ => none
  data := fun _ _ _ _ => none
  fieldsNil := ()
  fieldsCons := fun _ _ _ _ => ()
  listNil := ()
  listCons := fun _ _ _ _ => ()

noncomputable def scalarLiteralAlgebra (slots : Slots) (mnemonic : Dialect.Mnemonic)
    (attributes : List (String × Dialect.Attr)) :=
  { emptyLawAlgebra slots with
    real := fun domain =>
      if mnemonic == Dialect.realLiteralMnemonic domain then
        (Dialect.Read.rational? attributes).bind fun value =>
          if holds : domain.HoldsRat value = true then
            some (QuasiBorel.Hom.constant _ _
              (literalPoint (LiteralForm.real (place := .top) domain) ⟨value, holds⟩))
          else none
      else none }

noncomputable def scalarLiteralLaw (slots : Slots) (mnemonic : Dialect.Mnemonic)
    (attributes : List (String × Dialect.Attr)) (result : Ty) :=
  TyFold.Lazy.walk (scalarLiteralAlgebra slots mnemonic attributes) result

theorem scalarLiteralLaw_real (slots : Slots) (mnemonic : Dialect.Mnemonic)
    (attributes : List (String × Dialect.Attr)) (domain : Domain) :
    scalarLiteralLaw slots mnemonic attributes (.real domain) =
      (if mnemonic == Dialect.realLiteralMnemonic domain then
        (Dialect.Read.rational? attributes).bind fun value =>
          if holds : domain.HoldsRat value = true then
            some (QuasiBorel.Hom.constant _ _
              (literalPoint (LiteralForm.real (place := .top) domain) ⟨value, holds⟩))
          else none
      else none) :=
  rfl

noncomputable def rollLawAlgebra (slots : Slots) (layer : Nat) :=
  { emptyLawAlgebra slots with
    data := fun children fields sort _ =>
      (read slots layer (Ty.layer children fields sort)).map fun value =>
        QuasiBorel.Hom.comp (Meaning.Space.Data.roll fields sort) value }

noncomputable def rollLaw (slots : Slots) (layer : Nat) (result : Ty) :=
  TyFold.Lazy.walk (rollLawAlgebra slots layer) result

theorem rollLaw_data (slots : Slots) (layer : Nat) (children : Children) (fields : Fields children)
    (sort : Nat) :
    rollLaw slots layer (.data children fields sort) =
      (read slots layer (Ty.layer children fields sort)).map
        (QuasiBorel.Hom.comp (Meaning.Space.Data.roll fields sort)) :=
  rfl

noncomputable def unrollLawAlgebra (slots : Slots) (tree : Nat) (result : Ty) :=
  { fixedLawAlgebra slots result with
    data := fun children fields sort _ =>
      if same : Ty.layer children fields sort = result then
        (read slots tree (.data children fields sort)).map fun value =>
          same ▸ QuasiBorel.Hom.comp (Meaning.Space.Data.unroll fields sort) value
      else none }

noncomputable def unrollLaw (slots : Slots) (tree : Nat) (result inspected : Ty) :=
  TyFold.Lazy.walk (unrollLawAlgebra slots tree result) inspected

theorem unrollLaw_data (slots : Slots) (tree : Nat) (result : Ty) (children : Children)
    (fields : Fields children) (sort : Nat) :
    unrollLaw slots tree result (.data children fields sort) =
      (if same : Ty.layer children fields sort = result then
        (read slots tree (.data children fields sort)).map fun value =>
          same ▸ QuasiBorel.Hom.comp (Meaning.Space.Data.unroll fields sort) value
      else none) :=
  rfl

noncomputable def foldLawAlgebra (slots : Slots) (algebra tree : Nat) (result : Ty) :=
  { fixedLawAlgebra slots result with
    data := fun children fields sort _ =>
      (entry slots algebra).bind fun operand =>
        (Semantics.Data.algebraResults children.length operand.1).bind fun results =>
          if same : results.getD sort .unit = result then
            (read slots algebra (Ty.algebra fields results)).bind fun tuple =>
              (read slots tree (.data children fields sort)).map fun value =>
                same ▸ QuasiBorel.Hom.comp (Meaning.Space.Data.fold fields results sort)
                  (QuasiBorel.Space.pair value tuple)
          else none }

noncomputable def foldLaw (slots : Slots) (algebra tree : Nat) (result inspected : Ty) :=
  TyFold.Lazy.walk (foldLawAlgebra slots algebra tree result) inspected

theorem foldLaw_data (slots : Slots) (algebra tree : Nat) (result : Ty) (children : Children)
    (fields : Fields children) (sort : Nat) :
    foldLaw slots algebra tree result (.data children fields sort) =
      ((entry slots algebra).bind fun operand =>
        (Semantics.Data.algebraResults children.length operand.1).bind fun results =>
          if same : results.getD sort .unit = result then
            (read slots algebra (Ty.algebra fields results)).bind fun tuple =>
              (read slots tree (.data children fields sort)).map fun value =>
                same ▸ QuasiBorel.Hom.comp (Meaning.Space.Data.fold fields results sort)
                  (QuasiBorel.Space.pair value tuple)
          else none) :=
  rfl

/-- `church.positions`: the constant list of the shape its result type names. -/
noncomputable def positionsLaw (slots : Slots) (result : Ty) :
    Option (QuasiBorel.Hom (environment (context slots)) (space result)) :=
  (Semantics.Data.positionsShape? result).bind fun shape =>
    if same : Ty.list (.index shape) = result then
      some (same ▸ QuasiBorel.Hom.constant _ _
        (Meaning.FirstOrder.List.encode (element := .index shape) (Shape.enumerate shape)))
    else none

theorem positionsLaw_list (slots : Slots) (shape : Shape) :
    positionsLaw slots (.list (.index shape)) =
      some (QuasiBorel.Hom.constant _ _
        (Meaning.FirstOrder.List.encode (element := .index shape) (Shape.enumerate shape))) := by
  unfold positionsLaw
  rw [Semantics.Data.positionsShape?_list, Option.bind_some, dite_eq_left rfl]

theorem positionsLaw_type {slots : Slots} {result : Ty}
    {value : QuasiBorel.Hom (environment (context slots)) (space result)}
    (found : positionsLaw slots result = some value) :
    ∃ shape, result = .list (.index shape) := by
  obtain ⟨shape, _, found⟩ := Option.bind_eq_some_iff.mp found
  split at found
  · rename_i same
    exact ⟨shape, same.symm⟩
  · cases found

def DeclaredType (ty : Ty) : Prop :=
  ∃ (children : Children) (fields : Fields children) (sort : Nat), ty = .data children fields sort

def payloadTypeAlgebra (slots : Slots) (mnemonic : Dialect.Mnemonic)
    (attributes : List (String × Dialect.Attr)) (layer algebra tree : Nat) (result : Ty) :
    TyFold.Algebra
      (fun ty =>
        (∀ value,
            scalarLiteralLaw slots mnemonic attributes ty = some value →
              ∃ domain, ty = .real domain) ∧
          (∀ value, rollLaw slots layer ty = some value → DeclaredType ty) ∧
          (∀ value, unrollLaw slots tree result ty = some value → DeclaredType ty) ∧
          (∀ value, foldLaw slots algebra tree result ty = some value → DeclaredType ty))
      (fun _ => True) (fun _ => True) where
  unit := by refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> contradiction
  bool := by refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> contradiction
  atom := by refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> contradiction
  nat := by refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> contradiction
  real := by
    intro domain
    constructor
    · intros
      exact ⟨domain, rfl⟩
    · refine ⟨?_, ?_, ?_⟩ <;> intros <;> contradiction
  index := by intro shape; refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> contradiction
  product := by intro left right first second; refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> contradiction
  sum := by intro left right first second; refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> contradiction
  arrow := by
    intro argument result first second; refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> contradiction
  tensor := by intro shape element child; refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> contradiction
  thunk := by intro grade result child; refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> contradiction
  data := by
    intro children fields sort child
    constructor
    · intros
      contradiction
    · refine ⟨?_, ?_, ?_⟩ <;> intros <;> exact ⟨children, fields, sort, rfl⟩
  fieldsNil := trivial
  fieldsCons := fun _ _ _ _ => trivial
  listNil := trivial
  listCons := fun _ _ _ _ => trivial

theorem scalarLiteralLaw_type {slots : Slots} {mnemonic : Dialect.Mnemonic}
    {attributes : List (String × Dialect.Attr)} {result : Ty}
    {value : QuasiBorel.Hom (environment (context slots)) (space result)}
    (found : scalarLiteralLaw slots mnemonic attributes result = some value) :
    ∃ domain, result = .real domain :=
  (TyFold.walk (payloadTypeAlgebra slots mnemonic attributes 0 0 0 .unit) result).1 value found

theorem rollLaw_type {slots : Slots} {layer : Nat} {result : Ty}
    {value : QuasiBorel.Hom (environment (context slots)) (space result)}
    (found : rollLaw slots layer result = some value) :
    ∃ (children : Children) (fields : Fields children) (sort : Nat),
      result = .data children fields sort :=
  (TyFold.walk (payloadTypeAlgebra slots .unit [] layer 0 0 .unit) result).2.1 value found

theorem unrollLaw_type {slots : Slots} {tree : Nat} {result inspected : Ty}
    {value : QuasiBorel.Hom (environment (context slots)) (space result)}
    (found : unrollLaw slots tree result inspected = some value) :
    ∃ (children : Children) (fields : Fields children) (sort : Nat),
      inspected = .data children fields sort :=
  (TyFold.walk (payloadTypeAlgebra slots .unit [] 0 0 tree result) inspected).2.2.1 value found

theorem foldLaw_type {slots : Slots} {algebra tree : Nat} {result inspected : Ty}
    {value : QuasiBorel.Hom (environment (context slots)) (space result)}
    (found : foldLaw slots algebra tree result inspected = some value) :
    ∃ (children : Children) (fields : Fields children) (sort : Nat),
      inspected = .data children fields sort :=
  (TyFold.walk (payloadTypeAlgebra slots .unit [] 0 algebra tree result) inspected).2.2.2 value
    found

/-- A value operation without regions: a literal, a scalar operation, or a
structural one. It dispatches on the mnemonic first, so each family's clause
is one small match. -/
noncomputable def pureValue (slots : Slots) (mnemonic : Dialect.Mnemonic) (operands : List Nat)
    (result : Ty) (attributes : List (String × Dialect.Attr)) (regions : List Dialect.Region) :
    Option (QuasiBorel.Hom (environment (context slots)) (space result)) :=
  match regions with
  | _ :: _ => none
  | [] =>
      match mnemonic with
      | .unit =>
          match operands, result with
          | [], .unit => some (QuasiBorel.Hom.constant _ _ ())
          | _, _ => none
      | .boolean =>
          match operands, result with
          | [], .bool =>
              ((Dialect.Read.attribute? attributes "value").bind Dialect.Attr.bool?).map
                fun value => QuasiBorel.Hom.constant _ _ value
          | _, _ => none
      | .atom =>
          match operands, result with
          | [], .atom =>
              ((Dialect.Read.attribute? attributes "value").bind Dialect.Attr.string?).map
                fun value => QuasiBorel.Hom.constant _ _ value
          | _, _ => none
      | .natural =>
          match operands, result with
          | [], .nat => (naturalOf attributes).map fun value => QuasiBorel.Hom.constant _ _ value
          | _, _ => none
      | .real | .nonnegative | .positive | .interval =>
          match operands with
          | [] => scalarLiteralLaw slots mnemonic attributes result
          | _ => none
      | .atomEq =>
          match operands, result with
          | [left, right], .bool =>
              (read slots left .atom).bind fun first =>
                (read slots right .atom).map fun second =>
                  QuasiBorel.Hom.comp atomEq (QuasiBorel.Space.pair first second)
          | _, _ => none
      | .indexEq =>
          match operands, result with
          | [left, right], .bool =>
              (entry slots left).bind fun found =>
                match found.1 with
                | .index shape =>
                    (read slots left (.index shape)).bind fun first =>
                      (read slots right (.index shape)).map fun second =>
                        QuasiBorel.Hom.comp (indexEq shape) (QuasiBorel.Space.pair first second)
                | _ => binaryLaw slots .indexEq left right .bool
          | _, _ => none
      | .indexAdd | .indexSub =>
          match operands with
          | [left, right] =>
              indexLaw slots (if mnemonic = .indexAdd then .add else .sub) left right result
          | _ => none
      | .index =>
          match result with
          | .index shape =>
              (indexPoint slots operands shape).map fun value => QuasiBorel.Hom.constant _ _ value
          | _ => none
      | .tensor =>
          match operands, result with
          | [], .tensor shape element =>
              ((Dialect.Read.attribute? attributes "entries").bind (tensorPoint element shape)).map
                fun table => QuasiBorel.Hom.constant _ _ (ofIndex table)
          | _, _ => none
      | .reduceSum =>
          match operands with
          | [tensor] => reduceLaw slots .sum tensor result
          | _ => none
      | .reduceMax =>
          match operands with
          | [tensor] => reduceLaw slots .max tensor result
          | _ => none
      | .reduceMin =>
          match operands with
          | [tensor] => reduceLaw slots .min tensor result
          | _ => none
      | .reduceProd =>
          match operands with
          | [tensor] => reduceLaw slots .prod tensor result
          | _ => none
      | .pair =>
          match operands, result with
          | [first, second], .product left right =>
              (read slots first left).bind fun head =>
                (read slots second right).map fun tail => QuasiBorel.Space.pair head tail
          | _, _ => none
      | .first =>
          match operands with
          | [child] =>
              (entry slots child).bind fun found =>
                match found.1 with
                | .product _ right =>
                    (read slots child (.product result right)).map fun value =>
                      QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) value
                | _ => none
          | _ => none
      | .second =>
          match operands with
          | [child] =>
              (entry slots child).bind fun found =>
                match found.1 with
                | .product left _ =>
                    (read slots child (.product left result)).map fun value =>
                      QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _) value
                | _ => none
          | _ => none
      | .inl =>
          match operands, result with
          | [child], .sum left _ =>
              (read slots child left).map fun value =>
                QuasiBorel.Hom.comp (QuasiBorel.Space.inl _ _) value
          | _, _ => none
      | .inr =>
          match operands, result with
          | [child], .sum _ right =>
              (read slots child right).map fun value =>
                QuasiBorel.Hom.comp (QuasiBorel.Space.inr _ _) value
          | _, _ => none
      | .dataRoll =>
          match operands with
          | [layer] => rollLaw slots layer result
          | _ => none
      | .dataUnroll =>
          match operands with
          | [tree] => (entry slots tree).bind fun found => unrollLaw slots tree result found.1
          | _ => none
      | .dataFold =>
          match operands with
          | [algebra, tree] =>
              (entry slots tree).bind fun found => foldLaw slots algebra tree result found.1
          | _ => none
      | .positions =>
          match operands with
          | [] => positionsLaw slots result
          | _ => none
      | .select =>
          match operands with
          | [condition, onTrue, onFalse] =>
              (read slots condition .bool).bind fun flag =>
                (read slots onTrue result).bind fun first =>
                  (read slots onFalse result).map fun second => choose flag first second
          | _ => none
      | .ret =>
          match operands with
          | [value] => read slots value result
          | _ => none
      | .app =>
          match operands with
          | [function, argument] =>
              (entry slots function).bind fun found =>
                match found.1 with
                | .arrow domain _ =>
                    (read slots function (.arrow domain result)).bind fun apply =>
                      (read slots argument domain).map fun value =>
                        QuasiBorel.Hom.comp (QuasiBorel.Space.evaluate _ _)
                          (QuasiBorel.Space.pair apply value)
                | _ => none
          | _ => none
      | .tensorIndex =>
          match operands with
          | [tensor, index] =>
              (entry slots tensor).bind fun found =>
                match found.1 with
                | .tensor shape _ =>
                    (read slots tensor (.tensor shape result)).bind fun table =>
                      (read slots index (.index shape)).map fun coordinate =>
                        QuasiBorel.Hom.comp (QuasiBorel.Space.evaluate _ _)
                          (QuasiBorel.Space.pair table coordinate)
                | _ => none
          | _ => none
      | .dotGeneral =>
          match operands with
          | [lhs, rhs] => dotGeneralLaw slots lhs rhs result attributes
          | _ => none
      | .scatterAdd =>
          match operands with
          | [baseLevel, idxLevel, updLevel] => scatterAddLaw slots baseLevel idxLevel updLevel result
          | _ => none
      | .requirePositiveTotal =>
          match operands, result with
          | [child], .tensor shape (.real .nonneg) =>
              read slots child (.tensor shape (.real .nonneg))
          | _, _ => none
      | .realPi =>
          match operands, result with
          | [_], .real .positive => some (QuasiBorel.Hom.constant _ _ (nullaryValue .pi))
          | _, _ => none
      | .realWiden | .realClassify | .natToReal | .natFloor | .toNNReal | .realNeg | .realSqrt
      | .realExp | .realLog | .realLgamma | .realLog1p | .realSin | .realCos | .realAtan | .realNormalCdf | .realLogNormalCdf | .realTanh | .realLogistic =>
          match operands with
          | [child] => unaryLaw slots mnemonic child result
          | _ => none
      | .realAdd | .realMul | .realSub | .realDiv | .realLt | .natAdd | .natSub | .natMul | .natDiv | .natMod | .natLt =>
          match operands with
          | [left, right] => binaryLaw slots mnemonic left right result
          | _ => none
      | _ => none

theorem pureValue_real (slots : Slots) (domain : Domain) (result : Ty)
    (attributes : List (String × Dialect.Attr)) :
    pureValue slots (Dialect.realLiteralMnemonic domain) [] result attributes [] =
      scalarLiteralLaw slots (Dialect.realLiteralMnemonic domain) attributes result := by
  cases domain <;> rfl

theorem pureValue_dataRoll (slots : Slots) (layer : Nat) (result : Ty)
    (attributes : List (String × Dialect.Attr)) :
    pureValue slots .dataRoll [layer] result attributes [] = rollLaw slots layer result :=
  rfl

theorem pureValue_positions (slots : Slots) (result : Ty)
    (attributes : List (String × Dialect.Attr)) :
    pureValue slots .positions [] result attributes [] = positionsLaw slots result :=
  rfl

theorem pureValue_dataUnroll (slots : Slots) (tree : Nat) (result : Ty)
    (attributes : List (String × Dialect.Attr)) :
    pureValue slots .dataUnroll [tree] result attributes [] = (entry slots tree).bind fun found =>
      unrollLaw slots tree result found.1 :=
  rfl

theorem pureValue_dataFold (slots : Slots) (algebra tree : Nat) (result : Ty)
    (attributes : List (String × Dialect.Attr)) :
    pureValue slots .dataFold [algebra, tree] result attributes [] =
      (entry slots tree).bind fun found => foldLaw slots algebra tree result found.1 :=
  rfl

noncomputable def lamValueAlgebra (slots : Slots) (block : Option Ty)
    (readRegion : (argument result : Ty) →
      Option (QuasiBorel.Hom (environment (argument :: context slots)) (space result))) :=
  { emptyLawAlgebra slots with
    arrow := fun argument result _ _ =>
      if block = some argument then (readRegion argument result).map abstractValue else none }

noncomputable def lamValue (slots : Slots) (block : Option Ty)
    (readRegion : (argument result : Ty) →
      Option (QuasiBorel.Hom (environment (argument :: context slots)) (space result)))
    (result : Ty) :=
  TyFold.Lazy.walk (lamValueAlgebra slots block readRegion) result

theorem lamValue_arrow (slots : Slots) (block : Option Ty)
    (readRegion : (argument result : Ty) →
      Option (QuasiBorel.Hom (environment (argument :: context slots)) (space result)))
    (argument result : Ty) :
    lamValue slots block readRegion (.arrow argument result) =
      (if block = some argument then (readRegion argument result).map abstractValue else none) :=
  rfl

noncomputable def tabulateValueAlgebra (slots : Slots) (block : Option Ty)
    (readRegion : (argument result : Ty) →
      Option (QuasiBorel.Hom (environment (argument :: context slots)) (space result))) :=
  { emptyLawAlgebra slots with
    tensor := fun shape element _ =>
      if block = some (Ty.index shape) then (readRegion (Ty.index shape) element).map abstractValue
      else none }

noncomputable def tabulateValue (slots : Slots) (block : Option Ty)
    (readRegion : (argument result : Ty) →
      Option (QuasiBorel.Hom (environment (argument :: context slots)) (space result)))
    (result : Ty) :=
  TyFold.Lazy.walk (tabulateValueAlgebra slots block readRegion) result

theorem tabulateValue_tensor (slots : Slots) (block : Option Ty)
    (readRegion : (argument result : Ty) →
      Option (QuasiBorel.Hom (environment (argument :: context slots)) (space result)))
    (shape : Shape) (element : Ty) :
    tabulateValue slots block readRegion (.tensor shape element) =
      (if block = some (Ty.index shape) then (readRegion (Ty.index shape) element).map abstractValue
      else none) :=
  rfl

def valueTypeAlgebra (slots : Slots) (block : Option Ty)
    (readRegion : (argument result : Ty) →
      Option (QuasiBorel.Hom (environment (argument :: context slots)) (space result))) :
    TyFold.Algebra
      (fun ty =>
        (∀ value,
            lamValue slots block readRegion ty = some value →
              ∃ argument output, ty = .arrow argument output) ∧
          (∀ value,
            tabulateValue slots block readRegion ty = some value →
              ∃ shape element, ty = .tensor shape element))
      (fun _ => True) (fun _ => True) where
  unit := by constructor <;> intros <;> contradiction
  bool := by constructor <;> intros <;> contradiction
  atom := by constructor <;> intros <;> contradiction
  nat := by constructor <;> intros <;> contradiction
  real := by intro domain; constructor <;> intros <;> contradiction
  index := by intro shape; constructor <;> intros <;> contradiction
  product := by intro left right first second; constructor <;> intros <;> contradiction
  sum := by intro left right first second; constructor <;> intros <;> contradiction
  arrow := by
    intro argument result first second
    constructor
    · intros
      exact ⟨argument, result, rfl⟩
    · intros
      contradiction
  tensor := by
    intro shape element child
    constructor
    · intros
      contradiction
    · intros
      exact ⟨shape, element, rfl⟩
  thunk := by intro grade result child; constructor <;> intros <;> contradiction
  data := by intro children fields sort child; constructor <;> intros <;> contradiction
  fieldsNil := trivial
  fieldsCons := fun _ _ _ _ => trivial
  listNil := trivial
  listCons := fun _ _ _ _ => trivial

mutual

/-- One value operation's value, at the level it takes. A region under
`church.lam`, `church.tabulate` or `church.value_case` is read at its block
argument; every other value operation is `pureValue`. Code operations have
none. -/
noncomputable def opValue (slots : Slots) (next : Nat) :
    (op : Dialect.Op) → Option (QuasiBorel.Hom (environment (context slots)) (space op.result))
  | .mk mnemonic operands result attributes regions =>
      match mnemonic, operands, h : regions with
      | .lam, [], [region] =>
          lamValue slots region.argument
            (fun argument result => regionValue slots (next + 1) region argument result) result
      | .tabulate, [], [region] =>
          tabulateValue slots region.argument
            (fun argument result => regionValue slots (next + 1) region argument result) result
      | .valueCase, [scrutinee], [onLeft, onRight] =>
          match onLeft.argument, onRight.argument with
          | some left, some right =>
              (read slots scrutinee (.sum left right)).bind fun value =>
                (regionValue slots (next + 1) onLeft left result).bind fun first =>
                  (regionValue slots (next + 1 + onLeft.levels) onRight right result).map
                    fun second => sumCases value first second
          | _, _ => none
      | mnemonic, operands, regions => pureValue slots mnemonic operands result attributes regions
termination_by op => 2 * op.size
decreasing_by
  all_goals
    subst h
    simp only [Dialect.Op.size_eq, Dialect.Region.sizes] at *
    omega

/-- A region's value at its block argument, which takes the region's first
level. -/
noncomputable def regionValue (slots : Slots) (next : Nat) (region : Dialect.Region)
    (argument result : Ty) :
    Option (QuasiBorel.Hom (environment (argument :: context slots)) (space result)) :=
  opsValue (⟨next, argument, none⟩ :: slots) (next + 1) region.body fun final _ =>
    read final region.result result
termination_by 2 * region.size
decreasing_by
  all_goals
    simp only [Dialect.Region.size_eq] at *
    omega

/-- A list of value operations, then a continuation at the slots and level
they end at. Each operation extends the environment by its value. -/
noncomputable def opsValue {codomain : QuasiBorel.Space randomSource} (slots : Slots) (next : Nat) :
    List Dialect.Op →
      ((final : Slots) → Nat → Option (QuasiBorel.Hom (environment (context final)) codomain)) →
      Option (QuasiBorel.Hom (environment (context slots)) codomain)
  | [], continuation => continuation slots next
  | op :: rest, continuation =>
      (opValue slots next op).bind fun value =>
        (opsValue (Slot.of next op :: slots) (next + op.levels) rest continuation).map fun run =>
          QuasiBorel.Hom.comp run (QuasiBorel.Space.pair value (QuasiBorel.Hom.identity _))
termination_by ops => 2 * Dialect.Op.sizes ops + 1
decreasing_by
  all_goals
    simp only [Dialect.Op.sizes_cons] at *
    have positive := Dialect.Op.size_positive op
    omega

end

theorem opValue_lam_dispatch (slots : Slots) (next : Nat) (result : Ty)
    (attributes : List (String × Dialect.Attr)) (region : Dialect.Region) :
    opValue slots next (.mk .lam [] result attributes [region]) =
      lamValue slots region.argument
        (fun argument result => regionValue slots (next + 1) region argument result) result := by
  rw [opValue.eq_def]

theorem opValue_tabulate_dispatch (slots : Slots) (next : Nat) (result : Ty)
    (attributes : List (String × Dialect.Attr)) (region : Dialect.Region) :
    opValue slots next (.mk .tabulate [] result attributes [region]) =
      tabulateValue slots region.argument
        (fun argument result => regionValue slots (next + 1) region argument result) result := by
  rw [opValue.eq_def]

theorem opValue_lam_type {slots : Slots} {next : Nat} {result : Ty}
    {attributes : List (String × Dialect.Attr)} {region : Dialect.Region}
    {value : QuasiBorel.Hom (environment (context slots)) (space result)}
    (found : opValue slots next (.mk .lam [] result attributes [region]) = some value) :
    ∃ argument output, result = .arrow argument output := by
  rw [opValue_lam_dispatch] at found
  exact (TyFold.walk
      (valueTypeAlgebra slots region.argument
        (fun argument output => regionValue slots (next + 1) region argument output))
      result).1
    value found

theorem opValue_tabulate_type {slots : Slots} {next : Nat} {result : Ty}
    {attributes : List (String × Dialect.Attr)} {region : Dialect.Region}
    {value : QuasiBorel.Hom (environment (context slots)) (space result)}
    (found : opValue slots next (.mk .tabulate [] result attributes [region]) = some value) :
    ∃ shape element, result = .tensor shape element := by
  rw [opValue_tabulate_dispatch] at found
  exact (TyFold.walk
      (valueTypeAlgebra slots region.argument
        (fun argument output => regionValue slots (next + 1) region argument output))
      result).2
    value found

/-- Outside the three region-bearing value forms, the value law is its
nonrecursive payload law. The complement hypotheses keep the private matcher
inside this owner. -/
theorem opValue_payload (slots : Slots) (next : Nat) (mnemonic : Dialect.Mnemonic)
    (operands : List Nat) (result : Ty) (attributes : List (String × Dialect.Attr))
    (regions : List Dialect.Region)
    (noLam : ∀ argument resultBody region,
      mnemonic = .lam →
        operands = [] →
        result = .arrow argument resultBody →
        regions = [region] →
        False)
    (noTabulate : ∀ shape element region,
      mnemonic = .tabulate →
        operands = [] →
        result = .tensor shape element →
        regions = [region] →
        False)
    (noCase : ∀ scrutinee onLeft onRight,
      mnemonic = .valueCase → operands = [scrutinee] → regions = [onLeft, onRight] → False) :
    opValue slots next (.mk mnemonic operands result attributes regions) =
      pureValue slots mnemonic operands result attributes regions := by
  rw [opValue.eq_def]
  dsimp only
  cases mnemonic <;> try rfl
  case lam =>
    cases operands with
    | cons _ _ => rfl
    | nil =>
      cases regions with
      | nil => rfl
      | cons region rest =>
        cases rest with
        | cons _ _ => rfl
        | nil =>
          cases result <;> try rfl
          case arrow argument resultBody =>
            exact (noLam argument resultBody region rfl rfl rfl rfl).elim
  case tabulate =>
    cases operands with
    | cons _ _ => rfl
    | nil =>
      cases regions with
      | nil => rfl
      | cons region rest =>
        cases rest with
        | cons _ _ => rfl
        | nil =>
          cases result <;> try rfl
          case tensor shape element =>
            exact (noTabulate shape element region rfl rfl rfl rfl).elim
  case valueCase =>
    cases operands with
    | nil => rfl
    | cons scrutinee rest =>
      cases rest with
      | cons _ _ => rfl
      | nil =>
        cases regions with
        | nil => rfl
        | cons onLeft rest =>
          cases rest with
          | nil => rfl
          | cons onRight rest =>
            cases rest with
            | nil => exact (noCase scrutinee onLeft onRight rfl rfl rfl).elim
            | cons _ _ => rfl

theorem opValue_pure (slots : Slots) (next : Nat) (mnemonic : Dialect.Mnemonic)
    (operands : List Nat) (result : Ty) (attributes : List (String × Dialect.Attr)) :
    opValue slots next (.mk mnemonic operands result attributes []) =
      pureValue slots mnemonic operands result attributes [] :=
  opValue_payload slots next mnemonic operands result attributes []
    (by intro a b c hm ho ht hr; cases hr)
    (by intro a b c hm ho ht hr; cases hr) (by intro a b c hm ho hr; cases hr)

/-! ### The accepted part of a loop -/

/-- The zero law: a run that is not accepted carries no mass. -/
noncomputable def rejected (context : Ctx) (ty : Ty) :
    QuasiBorel.Hom (environment context) (laws .sfin (space ty)) :=
  QuasiBorel.Hom.constant _ _ (QuasiBorel.SFinite.zero (space ty))

/-- One attempt's continuation, as `accepted` takes it: a left unit runs `rest`
at the context, and a right payload is the answer. -/
noncomputable def retryKernel {context : Ctx} {ty : Ty}
    (rest : QuasiBorel.Hom (environment context) (laws .sfin (space ty))) :
    QuasiBorel.Hom (QuasiBorel.Space.product (environment context) (space (.sum .unit ty)))
      (laws .sfin (space ty)) :=
  QuasiBorel.Hom.comp
    (sumCases (lookup .head)
      (QuasiBorel.Hom.comp rest
        (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _) (QuasiBorel.Space.second _ _)))
      (QuasiBorel.Hom.comp (Laws.unit .sfin _) (QuasiBorel.Space.first _ _)))
    (QuasiBorel.Space.swap _ _)

/-- The accepted part of at most `count` attempts, as an s-finite law. A left
unit tries again, a right payload is the answer, and running out loses the mass
that is left. -/
noncomputable def accepted {context : Ctx} {ty : Ty}
    (attempt : QuasiBorel.Hom (environment context) (laws .sfin (space (.sum .unit ty)))) :
    Nat → QuasiBorel.Hom (environment context) (laws .sfin (space ty))
  | 0 => rejected context ty
  | count + 1 => Laws.bindContext .sfin attempt (retryKernel (accepted attempt count))

/-! ### A state loop -/

/-- One run's continuation, as `stateAccepted` takes it: a left state runs
`rest` at that state over the loop's context, and a right result is the
answer. -/
noncomputable def stateKernel {context : Ctx} {state ty : Ty}
    (rest : QuasiBorel.Hom (environment (state :: context)) (laws .sfin (space ty))) :
    QuasiBorel.Hom
      (QuasiBorel.Space.product (environment (state :: context)) (space (.sum state ty)))
      (laws .sfin (space ty)) :=
  QuasiBorel.Hom.comp
    (sumCases (lookup .head)
      (QuasiBorel.Hom.comp rest
        (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
          (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _)
            (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _) (QuasiBorel.Space.second _ _)))))
      (QuasiBorel.Hom.comp (Laws.unit .sfin _) (QuasiBorel.Space.first _ _)))
    (QuasiBorel.Space.swap _ _)

/-- The answered part of at most `count` runs of a state loop's step, as an
s-finite law at the state the loop starts from. A left state runs the step again
there, a right result is the answer, and running out loses the mass that is
left.

`step` maps the current state and the unchanged outer variables to an
s-finite law on either a new state (`Sum.inl`) or a final value (`Sum.inr`).
At count zero the result is the zero law. At a positive count the definition
integrates one step, returns each final value with its current mass, and
continues each new state with one fewer attempt. It keeps the original
weights and does not normalize the accepted part. No termination or mass-one
premise is required. -/
noncomputable def stateAccepted {context : Ctx} {state ty : Ty}
    (step : QuasiBorel.Hom (environment (state :: context)) (laws .sfin (space (.sum state ty)))) :
    Nat → QuasiBorel.Hom (environment (state :: context)) (laws .sfin (space ty))
  | 0 => rejected (state :: context) ty
  | count + 1 => Laws.bindContext .sfin step (stateKernel (stateAccepted step count))

/-- One run's continuation into the paths that answer at a later run: a left
state runs `rest` at that state over the loop's context, and a right result
carries no mass. -/
noncomputable def stateOnward {context : Ctx} {state ty : Ty}
    (rest : QuasiBorel.Hom (environment (state :: context)) (laws .sfin (space ty))) :
    QuasiBorel.Hom
      (QuasiBorel.Space.product (environment (state :: context)) (space (.sum state ty)))
      (laws .sfin (space ty)) :=
  QuasiBorel.Hom.comp
    (sumCases (lookup .head)
      (QuasiBorel.Hom.comp rest
        (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
          (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _)
            (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _) (QuasiBorel.Space.second _ _)))))
      (rejected _ ty))
    (QuasiBorel.Space.swap _ _)

/-- The part of a state loop's runs that first answers at run `count + 1`. -/
noncomputable def stateExit {context : Ctx} {state ty : Ty}
    (step : QuasiBorel.Hom (environment (state :: context)) (laws .sfin (space (.sum state ty)))) :
    Nat → QuasiBorel.Hom (environment (state :: context)) (laws .sfin (space ty))
  | 0 => Laws.bindContext .sfin step (stateKernel (rejected (state :: context) ty))
  | count + 1 => Laws.bindContext .sfin step (stateOnward (stateExit step count))

/-- Every run of a state loop's step until it answers, as an s-finite law at
the state the loop starts from: the sum, over the run at which it first
answers, of the paths that answer there. It holds no bound and loses only the
mass that never answers. -/
noncomputable def stateLeast {context : Ctx} {state ty : Ty}
    (step : QuasiBorel.Hom (environment (state :: context)) (laws .sfin (space (.sum state ty)))) :
    QuasiBorel.Hom (environment (state :: context)) (laws .sfin (space ty)) :=
  QuasiBorel.SFinite.sum (stateExit step)

/-- A state loop's law under a lowering's loops: the answered part of that many
runs within a bound, and every run until it answers when exact.

`step` is a quasi-Borel morphism from the current state and outer variables
to an s-finite law on either a new state or a final result. `Dialect.Loops`
selects the interpretation: `.within count` uses `stateAccepted`, keeping
only results returned within that many steps, while `.exact` uses
`stateLeast`, the sum over all finite first-return times. Both retain the
original weights without normalization. Neither definition assumes that the
loop terminates almost surely or that its resulting mass is one. -/
noncomputable def stateLaw {context : Ctx} {state ty : Ty}
    (step : QuasiBorel.Hom (environment (state :: context)) (laws .sfin (space (.sum state ty)))) :
    Dialect.Loops → QuasiBorel.Hom (environment (state :: context)) (laws .sfin (space ty))
  | .within count => stateAccepted step count
  | .exact => stateLeast step

/-! ### A forward fold -/

/-- A forward fold's law at grade `grade`: from the start, each element of the
list binds the step's law at the element and the current state into the rest
of the fold, and the end of the list is the Dirac law of the state. -/
noncomputable def iterateLaw {parameter : QuasiBorel.Space randomSource} {element state : Ty}
    (grade : Grade) (values : QuasiBorel.Hom parameter (space (.list element)))
    (start : QuasiBorel.Hom parameter (space state))
    (step : QuasiBorel.Hom (QuasiBorel.Space.product (space (.product element state)) parameter)
      (laws grade (space state))) : QuasiBorel.Hom parameter (laws grade (space state)) :=
  QuasiBorel.Hom.comp (QuasiBorel.Space.evaluate _ _)
    (QuasiBorel.Space.pair
      (QuasiBorel.Hom.comp
        (listFoldValue (element := element) (result := .arrow state (.thunk grade state))
          (QuasiBorel.Space.curry
            (QuasiBorel.Hom.comp (Laws.unit grade _) (QuasiBorel.Space.second _ _)))
          (QuasiBorel.Space.curry (Laws.bindContext grade
            (QuasiBorel.Hom.comp step
              (QuasiBorel.Space.pair
                (QuasiBorel.Space.pair
                  (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.first _ _))
                  (QuasiBorel.Space.second _ _))
                (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _)
                  (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _)
                    (QuasiBorel.Space.first _ _)))))
            (QuasiBorel.Hom.comp (QuasiBorel.Space.evaluate _ _)
              (QuasiBorel.Space.pair
                (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _)
                  (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _)
                    (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _)
                      (QuasiBorel.Space.first _ _))))
                (QuasiBorel.Space.second _ _))))))
        (QuasiBorel.Space.pair values (QuasiBorel.Hom.identity _)))
      start)

/-! ### The law layer

An operation's law at a grade: a value operation is the Dirac law of its value,
a draw is its primitive's law, and a code case and a `vmap` read their regions'
laws as the source's `sumCases` and `vmap` do. A state loop with a bound is the
answered part of that many runs of its region's law from its operand, and one
without is every run until it answers (`stateLaw`), `fail` is
the zero law at `sfin` and has none at `prob`, and a forward fold
binds its region's law once per element. A list of operations
binds each operation's law into the rest, and ends in a continuation that reads
the slots it reaches. -/

mutual

/-- One operation's law at grade `grade`, at the level it takes. -/
noncomputable def opLaw (grade : Grade) (slots : Slots) (next : Nat) :
    (op : Dialect.Op) →
      Option (QuasiBorel.Hom (environment (context slots)) (laws grade (space op.result)))
  | .mk mnemonic operands result attributes regions =>
      match mnemonic, operands, result, _h : regions with
      | .uniform, [], .real .unitInterval, [] =>
          some (QuasiBorel.Hom.comp (Laws.widenLeft .prob grade _)
            (QuasiBorel.Hom.comp (primitiveValue .uniform) (QuasiBorel.Space.terminate _)))
      | .categorical, [weights], .index [count], [] =>
          if nonzero : count ≠ 0 then
            (read slots weights (.tensor [count] (.real .nonneg))).map fun table =>
              QuasiBorel.Hom.comp (Laws.widenLeft .prob grade _)
                (QuasiBorel.Hom.comp (@categoricalValue count ⟨nonzero⟩) table)
          else none
      | .codeCase, [scrutinee], result, [onLeft, onRight] =>
          match onLeft.argument, onRight.argument with
          | some left, some right =>
              (read slots scrutinee (.sum left right)).bind fun value =>
                (regionLaw grade slots (next + 1) onLeft left result).bind fun first =>
                  (regionLaw grade slots (next + 1 + onLeft.levels) onRight right result).map
                    fun second => sumCases value first second
          | _, _ => none
      | .vmap, [values], .tensor shape element, [region] =>
          match region.argument with
          | some argument =>
              (read slots values (.tensor shape argument)).bind fun table =>
                (regionLaw grade slots (next + 1) region argument element).map fun body =>
                  vmapValue table body
          | none => none
      | .stateLoop, [initial], result, [region] =>
          match grade, region.argument, Dialect.Loops.of attributes with
          | .sfin, some state, some loops =>
              (read slots initial state).bind fun start =>
                (regionLaw .sfin slots (next + 1) region state (.sum state result)).map fun step =>
                  QuasiBorel.Hom.comp (stateLaw step loops)
                    (QuasiBorel.Space.pair start (QuasiBorel.Hom.identity _))
          | _, _, _ => none
      | .fail, [], result, [] =>
          match grade with
          | .sfin => some (rejected (context slots) result)
          | .prob => none
      | .dataChain, [values, initial, captures], result, [region] =>
          match attributes, region.argument with
          | [], some (.product capture (.product element _)) =>
              (read slots values (.list element)).bind fun list =>
                (read slots initial result).bind fun start =>
                  (read slots captures capture).bind fun captured =>
                    (regionLaw grade slots (next + 1) region
                        (.product capture (.product element result)) result).map
                      fun step =>
                        iterateLaw grade list start
                          (QuasiBorel.Hom.comp step
                            (QuasiBorel.Space.pair
                              (QuasiBorel.Space.pair
                                (QuasiBorel.Hom.comp captured (QuasiBorel.Space.second _ _))
                                (QuasiBorel.Space.first _ _))
                              (QuasiBorel.Space.second _ _)))
          | _, _ => none
      | .shapeChain, [initial, captures], result, [region] =>
          match attributes, region.argument with
          | [], some (.product capture (.product element _)) =>
              (positionsLaw slots (.list element)).bind fun list =>
                (read (⟨next, .list element, none⟩ :: slots) initial result).bind fun start =>
                  (read (⟨next, .list element, none⟩ :: slots) captures capture).bind
                    fun captured =>
                      (regionLaw grade (⟨next, .list element, none⟩ :: slots) (next + 1) region
                          (.product capture (.product element result)) result).map
                        fun step =>
                          QuasiBorel.Hom.comp
                            (iterateLaw (element := element) grade
                              (QuasiBorel.Space.first (space (.list element))
                                (environment (context slots)))
                              start
                              (QuasiBorel.Hom.comp step
                                (QuasiBorel.Space.pair
                                  (QuasiBorel.Space.pair
                                    (QuasiBorel.Hom.comp captured (QuasiBorel.Space.second _ _))
                                    (QuasiBorel.Space.first _ _))
                                  (QuasiBorel.Space.second _ _))))
                            (QuasiBorel.Space.pair list (QuasiBorel.Hom.identity _))
          | _, _ => none
      | .uniform, _, _, _ | .categorical, _, _, _ | .codeCase, _, _, _ | .vmap, _, _, _
      | .stateLoop, _, _, _ | .fail, _, _, _ | .dataChain, _, _, _ | .shapeChain, _, _, _ => none
      | mnemonic, operands, result, regions =>
          (opValue slots next (.mk mnemonic operands result attributes regions)).map fun value =>
            QuasiBorel.Hom.comp (Laws.unit grade _) value
termination_by op => 2 * op.size
decreasing_by
  all_goals
    subst _h
    simp only [Dialect.Op.size_eq, Dialect.Region.sizes, Dialect.Region.size_eq] at *
    omega

/-- A code region's law at its block argument, read at the level it yields. -/
noncomputable def regionLaw (grade : Grade) (slots : Slots) (next : Nat) (region : Dialect.Region)
    (argument result : Ty) :
    Option (QuasiBorel.Hom (environment (argument :: context slots)) (laws grade (space result))) :=
  opsLaw grade (⟨next, argument, none⟩ :: slots) (next + 1) region.body fun final _ =>
    (read final region.result result).map fun value => QuasiBorel.Hom.comp (Laws.unit grade _) value
termination_by 2 * region.size
decreasing_by
  all_goals
    simp only [Dialect.Region.size_eq] at *
    omega

/-- A list of operations, then a continuation at the slots and level they end
at. Each operation's law is bound into the rest. -/
noncomputable def opsLaw {codomain : QuasiBorel.Space randomSource} (grade : Grade) (slots : Slots)
    (next : Nat) :
    List Dialect.Op →
      ((final : Slots) →
        Nat →
        Option (QuasiBorel.Hom (environment (context final)) (laws grade codomain))) →
      Option (QuasiBorel.Hom (environment (context slots)) (laws grade codomain))
  | [], continuation => continuation slots next
  | op :: rest, continuation =>
      (opLaw grade slots next op).bind fun source =>
        (opsLaw grade (Slot.of next op :: slots) (next + op.levels) rest continuation).map
          fun run =>
            Laws.bindContext grade source (QuasiBorel.Hom.comp run (QuasiBorel.Space.swap _ _))
termination_by ops => 2 * Dialect.Op.sizes ops + 1
decreasing_by
  all_goals
    simp only [Dialect.Op.sizes_cons] at *
    have positive := Dialect.Op.size_positive op
    omega

end

end Law

/-! ### A module -/

/-- A closed module's law over the value its entry region yields. The entry
takes no block argument and its body starts at level one, as in `runModule`. It
is s-finite, because a loop that exhausts its bound loses its mass, and an
exact loop loses the mass that never answers.

`result` is the requested output type. On success, the returned morphism maps
the empty input environment to a law on the mathematical values of that type.
A morphism is a map preserving the quasi-Borel structure, and an s-finite law
is a countable sum of finite measures. The interpretation reads the module's
operations independently of the source program. `none` means this
interpretation could not construct a law, for example because an operand's
type or the entry signature does not match. It does not denote the zero law.
This definition supplies mathematical semantics, not a native execution. -/
noncomputable def Dialect.Module.law (result : Ty) (module : Module) :
    Option (QuasiBorel.Hom (environment []) (laws .sfin (space result))) :=
  match module.entry.argument with
  | some _ => none
  | none =>
      Law.opsLaw .sfin [] 1 module.entry.body fun final _ =>
        (Law.read final module.entry.result result).map fun value =>
          QuasiBorel.Hom.comp (Laws.unit .sfin _) value

/-- An open module's law at its one argument, which takes level one, as in
`runModuleAt`.

The argument and result types specify the mathematical input and output
spaces. On success, the returned morphism assigns each argument an s-finite
law on results. The one-variable environment is represented as the argument
paired with the empty environment. The module must declare an entry argument
of the requested type, and its operations and result must admit the typed
interpretation. A returned `none` reports failure to construct this law, not
a zero measure. This interpretation does not run the native compiler. -/
noncomputable def Dialect.Module.lawAt (argument result : Ty) (module : Module) :
    Option (QuasiBorel.Hom (environment [argument]) (laws .sfin (space result))) :=
  match module.entry.argument with
  | none => none
  | some _ => Law.regionLaw .sfin [] 1 module.entry argument result

end RePPL.Choir
