import RePPL.Choir.Semantics
import RePPL.Ch.HigherOrder.Values
import Trust.Claim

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

open RePPL.Ch RePPL.Ch.HigherOrder
open Problib Problib.Probability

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
  (entry slots level).bind fun found =>
    if same : found.1 = ty then some (same ▸ found.2) else none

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
def naturalOf (attributes : List (String × Attr)) : Option Nat :=
  ((attribute? attributes "value").bind Attr.int?).bind fun value =>
    if 0 ≤ value then some value.toNat else none

/-- The natural an operation writes as a constant: a `church.natural`'s. -/
def Slot.natural? : Op → Option Nat
  | .mk .natural [] .nat attributes [] => naturalOf attributes
  | _ => none

/-- The slot an operation fills at `next`. Its type is the type the operation
declares, so a value read through it needs no cast. -/
def Slot.of (next : Nat) (op : Op) : Slot := ⟨next, op.result, Slot.natural? op⟩

/-! ### Points of attributes -/

/-- A scalar literal's point, read from its attributes as the finite semantics
reads it, through the analytic base. -/
noncomputable def scalarPoint : (ty : Ty) → Attr → Option (space ty).Carrier
  | .bool, attr => attr.bool?
  | .nat, attr => attr.int?.bind fun value => if 0 ≤ value then some value.toNat else none
  | .real, attr => attr.rational?.map Semantics.base.realLiteral
  | .nnreal, attr =>
      attr.rational?.bind fun value =>
        if nonnegative : 0 ≤ value then
          some (Semantics.base.nnrealLiteral (NNRat.ofRat value nonnegative))
        else
          none
  | .positive, attr =>
      attr.rational?.bind fun value =>
        if positive : 0 < value then some (Semantics.base.positiveLiteral ⟨value, positive⟩)
        else none
  | .unitInterval, attr =>
      attr.rational?.bind fun value =>
        if nonnegative : 0 ≤ value then
          if atMostOne : value ≤ 1 then
            some (Semantics.base.intervalLiteral ⟨NNRat.ofRat value nonnegative, atMostOne⟩)
          else
            none
        else
          none
  | .index shape, .array items => readCoordinates shape items
  | .product left right, .array [first, second] =>
      (scalarPoint left first).bind fun a => (scalarPoint right second).map fun b => (a, b)
  | .tensor shape element, attr =>
      (readTensorWith (scalarPoint element) shape attr).map ofIndex
  | _, _ => none

/-- Read finite tensor axes through each entry's QBS point. -/
noncomputable def tensorPoint (element : Ty) :
    (shape : Shape) → Attr → Option (Shape.Index shape → (space element).Carrier) :=
  readTensorWith (scalarPoint element)

/-- An index whose coordinates are constants below their extents. -/
def indexPoint (slots : Slots) : List Nat → (shape : Shape) → Option (Shape.Index shape)
  | [], [] => some ()
  | level :: levels, extent :: rest =>
      (natural slots level).bind fun coordinate =>
        if below : coordinate < extent then
          (indexPoint slots levels rest).map fun tail => (⟨coordinate, below⟩, tail)
        else
          none
  | _, _ => none

/-! ### Scalar operations

A mnemonic names a family, and the carrier picks the member: `real_add` at
positive operands is `positiveAdd`. The operand types come from the slots. -/

/-- The binary operation a mnemonic names at its operand and result types. -/
def binaryOf : (mnemonic : Mnemonic) → (left right result : Ty) →
    Option (BinaryOp left right result)
  | .intervalLt, .unitInterval, .unitInterval, .bool => some .intervalLt
  | .realAdd, .real, .real, .real => some .realAdd
  | .realMul, .real, .real, .real => some .realMul
  | .realSub, .real, .real, .real => some .realSub
  | .realDiv, .real, .real, .real => some .realDiv
  | .realLt, .real, .real, .bool => some .realLt
  | .nnrealAdd, .nnreal, .nnreal, .nnreal => some .nnrealAdd
  | .nnrealMul, .nnreal, .nnreal, .nnreal => some .nnrealMul
  | .realAdd, .positive, .positive, .positive => some .positiveAdd
  | .realAdd, .positive, .nnreal, .positive => some .positiveAddNNReal
  | .realMul, .positive, .positive, .positive => some .positiveMul
  | .realDiv, .positive, .positive, .positive => some .positiveDiv
  | .realDiv, .real, .positive, .real => some .realDivPositive
  | .indexEq, .nat, .nat, .bool => some .natEq
  | .natAdd, .nat, .nat, .nat => some .natAdd
  | .natSub, .nat, .nat, .nat => some .natSub
  | .natLt, .nat, .nat, .bool => some .natLt
  | _, _, _, _ => none

/-- The unary operation a mnemonic names at its operand and result types. -/
def unaryOf : (mnemonic : Mnemonic) → (operand result : Ty) → Option (UnaryOp operand result)
  | .natToReal, .nat, .real => some .natToReal
  | .natFloor, .real, .nat => some .natFloor
  | .intervalToReal, .unitInterval, .real => some .intervalToReal
  | .intervalToNNReal, .unitInterval, .nnreal => some .intervalToNNReal
  | .toNNReal, .real, .nnreal => some .toNNReal
  | .nnrealToReal, .nnreal, .real => some .nnrealToReal
  | .positiveToReal, .positive, .real => some .positiveToReal
  | .positiveToNNReal, .positive, .nnreal => some .positiveToNNReal
  | .realNeg, .real, .real => some .realNeg
  | .realSqrt, .positive, .positive => some .positiveSqrt
  | .realExp, .real, .positive => some .expPositive
  | .realLog, .positive, .real => some .logPositive
  | .realLgamma, .positive, .real => some .lgamma
  | .realLog1p, .real, .real => some .log1p
  | .realSin, .real, .real => some .sin
  | .realCos, .real, .real => some .cos
  | .realAtan, .real, .real => some .atan
  | .realNormalCdf, .real, .unitInterval => some .normalCdf
  | .realLogNormalCdf, .real, .real => some .logNormalCdf
  | .toPositive, .real, .sum .unit .positive => some .toPositive
  | _, _, _ => none

/-- The library function a mnemonic names at a real operand and result, as
`Code.realFn` lowers it. -/
def realFunctionOf : Mnemonic → Option RealFunction
  | .realExp => some .exp
  | .realLog => some .log
  | .realSqrt => some .sqrt
  | .realPi => some .pi
  | _ => none

/-- A scalar operation of one operand. -/
noncomputable def unaryLaw (slots : Slots) (mnemonic : Mnemonic) (child : Nat) (result : Ty) :
    Option (QuasiBorel.Hom (environment (context slots)) (space result)) :=
  (entry slots child).bind fun found =>
    match unaryOf mnemonic found.1 result with
    | some op =>
        (read slots child found.1).map fun value => QuasiBorel.Hom.comp (unaryValue op) value
    | none =>
        (realFunctionOf mnemonic).bind fun function =>
          (read slots child .real).bind fun value =>
            declared (QuasiBorel.Hom.comp (realFunctionValue function) value)

/-- A scalar operation of two operands. -/
noncomputable def binaryLaw (slots : Slots) (mnemonic : Mnemonic) (left right : Nat)
    (result : Ty) : Option (QuasiBorel.Hom (environment (context slots)) (space result)) :=
  (entry slots left).bind fun first =>
    (entry slots right).bind fun second =>
      (binaryOf mnemonic first.1 second.1 result).bind fun op =>
        (read slots left first.1).bind fun leftValue =>
          (read slots right second.1).map fun rightValue =>
            QuasiBorel.Hom.comp (binaryValue op) (QuasiBorel.Space.pair leftValue rightValue)

/-- Checked arithmetic reads each rank-one extent and preserves its declared result. -/
noncomputable def indexLaw (slots : Slots) (op : IndexArith) (left right : Nat)
    (result : Ty) : Option (QuasiBorel.Hom (environment (context slots)) (space result)) :=
  (entry slots left).bind fun first =>
    (entry slots right).bind fun second =>
      match first.1, second.1 with
      | .index [n], .index [m] =>
          (read slots left (.index [n])).bind fun a =>
            (read slots right (.index [m])).bind fun b =>
              declared (QuasiBorel.Hom.comp (indexArith op) (QuasiBorel.Space.pair a b))
      | _, _ => none

/-- A reduction of a stored numeric tensor. -/
noncomputable def reduceLaw (slots : Slots) (op : Reduction) (tensor : Nat) (result : Ty) :
    Option (QuasiBorel.Hom (environment (context slots)) (space result)) :=
  (entry slots tensor).bind fun found =>
    match found.1, result with
    | .tensor shape _, .real =>
        (read slots tensor (.tensor shape .real)).map fun value =>
          QuasiBorel.Hom.comp (reduce shape op .real) value
    | .tensor shape _, .nnreal =>
        (read slots tensor (.tensor shape .nnreal)).map fun value =>
          QuasiBorel.Hom.comp (reduce shape op .nnreal) value
    | _, _ => none

/-! ### The deterministic layer

A value operation extends the environment by one value. A region under
`church.lam`, `church.tabulate` or `church.value_case` is a morphism out of its
block argument and the environment around it. -/

/-- A value operation without regions: a literal, a scalar operation, or a
structural one. It dispatches on the mnemonic first, so each family's clause
is one small match. -/
noncomputable def pureValue (slots : Slots) (mnemonic : Mnemonic) (operands : List Nat)
    (result : Ty) (attributes : List (String × Attr)) (regions : List Region) :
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
          ((attribute? attributes "value").bind Attr.bool?).map fun value =>
            QuasiBorel.Hom.constant _ _ value
      | _, _ => none
  | .atom =>
      match operands, result with
      | [], .atom =>
          ((attribute? attributes "value").bind Attr.string?).map fun value =>
            QuasiBorel.Hom.constant _ _ value
      | _, _ => none
  | .natural =>
      match operands, result with
      | [], .nat => (naturalOf attributes).map fun value => QuasiBorel.Hom.constant _ _ value
      | _, _ => none
  | .real =>
      match operands, result with
      | [], .real =>
          (rational? attributes).map fun value =>
            QuasiBorel.Hom.constant _ _ (Semantics.base.realLiteral value)
      | _, _ => none
  | .nonnegative =>
      match operands, result with
      | [], .nnreal =>
          (rational? attributes).bind fun value =>
            if nonnegative : 0 ≤ value then
              some (QuasiBorel.Hom.constant _ _
                (Semantics.base.nnrealLiteral (NNRat.ofRat value nonnegative)))
            else
              none
      | _, _ => none
  | .positive =>
      match operands, result with
      | [], .positive =>
          (rational? attributes).bind fun value =>
            if positive : 0 < value then
              some (QuasiBorel.Hom.constant _ _
                (Semantics.base.positiveLiteral ⟨value, positive⟩))
            else
              none
      | _, _ => none
  | .interval =>
      match operands, result with
      | [], .unitInterval =>
          (rational? attributes).bind fun value =>
            if nonnegative : 0 ≤ value then
              if atMostOne : value ≤ 1 then
                some (QuasiBorel.Hom.constant _ _
                  (Semantics.base.intervalLiteral ⟨NNRat.ofRat value nonnegative, atMostOne⟩))
              else
                none
            else
              none
      | _, _ => none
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
          ((attribute? attributes "entries").bind (tensorPoint element shape)).map fun table =>
            QuasiBorel.Hom.constant _ _ (ofIndex table)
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
  | .listNil =>
      match operands, result with
      | [], .list _ => some (QuasiBorel.Hom.constant _ _ [])
      | _, _ => none
  | .listCons =>
      match operands, result with
      | [head, tail], .list element =>
          (read slots head element).bind fun first =>
            (read slots tail (.list element)).map fun rest =>
              QuasiBorel.Hom.comp (QuasiBorel.Space.listCons _) (QuasiBorel.Space.pair first rest)
      | _, _ => none
  | .listView =>
      match operands with
      | [child] =>
          (entry slots child).bind fun found =>
            match found.1 with
            | .list element =>
                (read slots child (.list element)).bind fun value =>
                  declared (source := .sum .unit (.product element (.list element)))
                    (QuasiBorel.Hom.comp
                      (QuasiBorel.Space.sumMap (QuasiBorel.Hom.constant _ (space .unit) ())
                        (QuasiBorel.Hom.identity _))
                      (QuasiBorel.Hom.comp (QuasiBorel.Space.listView _) value))
            | _ => none
      | _ => none
  | .listFold =>
      match operands with
      | [step, initial, values] =>
          (entry slots values).bind fun found =>
            match found.1 with
            | .list element =>
                (read slots step (.arrow element (.arrow result result))).bind fun step =>
                  (read slots initial result).bind fun initial =>
                    (read slots values (.list element)).map fun values =>
                      QuasiBorel.Hom.comp
                        (QuasiBorel.Space.listFold initial
                          (QuasiBorel.Hom.comp (QuasiBorel.Space.evaluate _ _)
                            (QuasiBorel.Space.pair
                              (QuasiBorel.Hom.comp (QuasiBorel.Space.evaluate _ _)
                                (QuasiBorel.Space.pair
                                  (QuasiBorel.Hom.comp step
                                    (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _)
                                      (QuasiBorel.Space.second _ _)))
                                  (QuasiBorel.Space.first _ _)))
                              (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _)
                                (QuasiBorel.Space.second _ _)))))
                        (QuasiBorel.Space.pair values (QuasiBorel.Hom.identity _))
            | _ => none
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
  -- `real_pi` is the constant function: at a positive result it is the constant
  -- itself, and at a real result the library call, and both ignore the operand.
  | .realPi =>
      match operands, result with
      | [_], .positive => some (QuasiBorel.Hom.constant _ _ (nullaryValue .positivePi))
      | [child], result => unaryLaw slots .realPi child result
      | _, _ => none
  | .natToReal | .natFloor | .intervalToReal | .intervalToNNReal | .toNNReal | .nnrealToReal
  | .positiveToReal
  | .positiveToNNReal | .toPositive | .realNeg | .realSqrt | .realExp | .realLog | .realLgamma
  | .realLog1p | .realSin | .realCos | .realAtan | .realNormalCdf | .realLogNormalCdf =>
      match operands with
      | [child] => unaryLaw slots mnemonic child result
      | _ => none
  | .intervalLt | .realAdd | .realMul | .realSub | .realDiv | .realLt | .nnrealAdd
  | .nnrealMul | .natAdd | .natSub | .natLt =>
      match operands with
      | [left, right] => binaryLaw slots mnemonic left right result
      | _ => none
  | _ => none

mutual

/-- One value operation's value, at the level it takes. A region under
`church.lam`, `church.tabulate` or `church.value_case` is read at its block
argument; every other value operation is `pureValue`. Code operations have
none. -/
noncomputable def opValue (slots : Slots) (next : Nat) :
    (op : Op) → Option (QuasiBorel.Hom (environment (context slots)) (space op.result))
  | .mk mnemonic operands result attributes regions =>
      match mnemonic, operands, result, h : regions with
      | .lam, [], .arrow argument result, [region] =>
          if region.argument = some argument then
            (regionValue slots (next + 1) region argument result).map abstractValue
          else
            none
      | .tabulate, [], .tensor shape element, [region] =>
          if region.argument = some (.index shape) then
            (regionValue slots (next + 1) region (.index shape) element).map abstractValue
          else
            none
      | .valueCase, [scrutinee], result, [onLeft, onRight] =>
          match onLeft.argument, onRight.argument with
          | some left, some right =>
              (read slots scrutinee (.sum left right)).bind fun value =>
                (regionValue slots (next + 1) onLeft left result).bind fun first =>
                  (regionValue slots (next + 1 + onLeft.levels) onRight right result).map
                    fun second => sumCases value first second
          | _, _ => none
      | mnemonic, operands, result, regions =>
          pureValue slots mnemonic operands result attributes regions
termination_by op => 2 * op.size
decreasing_by
  all_goals
    subst h
    simp only [Op.size_eq, Region.sizes] at *
    omega

/-- A region's value at its block argument, which takes the region's first
level. -/
noncomputable def regionValue (slots : Slots) (next : Nat) (region : Region)
    (argument result : Ty) :
    Option (QuasiBorel.Hom (environment (argument :: context slots)) (space result)) :=
  opsValue (⟨next, argument, none⟩ :: slots) (next + 1) region.body
    fun final _ => read final region.result result
termination_by 2 * region.size
decreasing_by
  all_goals
    simp only [Region.size_eq] at *
    omega

/-- A list of value operations, then a continuation at the slots and level
they end at. Each operation extends the environment by its value. -/
noncomputable def opsValue {codomain : QuasiBorel.Space randomSource} (slots : Slots)
    (next : Nat) :
    List Op →
      ((final : Slots) → Nat →
        Option (QuasiBorel.Hom (environment (context final)) codomain)) →
      Option (QuasiBorel.Hom (environment (context slots)) codomain)
  | [], continuation => continuation slots next
  | op :: rest, continuation =>
      (opValue slots next op).bind fun value =>
        (opsValue (Slot.of next op :: slots) (next + op.levels) rest continuation).map fun run =>
          QuasiBorel.Hom.comp run
            (QuasiBorel.Space.pair value (QuasiBorel.Hom.identity _))
termination_by ops => 2 * Op.sizes ops + 1
decreasing_by
  all_goals
    simp only [Op.sizes_cons] at *
    have positive := Op.size_positive op
    omega

end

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

/-! ### A forward fold -/

/-- A forward fold's law at grade `grade`: from the start, each element of the
list binds the step's law at the element and the current state into the rest
of the fold, and the end of the list is the Dirac law of the state. -/
noncomputable def iterateLaw {parameter : QuasiBorel.Space randomSource} {element state : Ty}
    (grade : Grade) (values : QuasiBorel.Hom parameter (space (.list element)))
    (start : QuasiBorel.Hom parameter (space state))
    (step : QuasiBorel.Hom (QuasiBorel.Space.product (space (.product element state)) parameter)
      (laws grade (space state))) :
    QuasiBorel.Hom parameter (laws grade (space state)) :=
  QuasiBorel.Hom.comp (QuasiBorel.Space.evaluate _ _)
    (QuasiBorel.Space.pair
      (QuasiBorel.Hom.comp
        (QuasiBorel.Space.listFold
          (QuasiBorel.Space.curry
            (QuasiBorel.Hom.comp (Laws.unit grade _) (QuasiBorel.Space.second _ _)))
          (QuasiBorel.Space.curry
            (Laws.bindContext grade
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
laws as the source's `sumCases` and `vmap` do. A loop with a budget is the
accepted part of that many attempts of its region's law, and a forward fold
binds its region's law once per element. A list of operations
binds each operation's law into the rest, and ends in a continuation that reads
the slots it reaches. -/

mutual

/-- One operation's law at grade `grade`, at the level it takes. -/
noncomputable def opLaw (grade : Grade) (slots : Slots) (next : Nat) :
    (op : Op) →
      Option (QuasiBorel.Hom (environment (context slots)) (laws grade (space op.result)))
  | .mk mnemonic operands result attributes regions =>
      match mnemonic, operands, result, h : regions with
      | .uniform, [], .unitInterval, [] =>
          some (QuasiBorel.Hom.comp (Laws.widenLeft .prob grade _)
            (QuasiBorel.Hom.comp (primitiveValue .uniform) (QuasiBorel.Space.terminate _)))
      | .categorical, [weights], .index [count], [] =>
          if nonzero : count ≠ 0 then
            (read slots weights (.tensor [count] .nnreal)).map fun table =>
              QuasiBorel.Hom.comp (Laws.widenLeft .prob grade _)
                (QuasiBorel.Hom.comp (@categoricalValue count ⟨nonzero⟩) table)
          else
            none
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
      | .loop, [], result, [attempt] =>
          match grade, attempt.argument, boundOf attributes with
          | .sfin, none, some bound =>
              (opsLaw .sfin slots (next + 1) attempt.body fun final _ =>
                  (read final attempt.result (.sum .unit result)).map fun value =>
                    QuasiBorel.Hom.comp (Laws.unit .sfin _) value).map fun law =>
                accepted law bound
          | _, _, _ => none
      | .listIterate, [initial, values], result, [region] =>
          match region.argument with
          | some (.product element _) =>
              (read slots values (.list element)).bind fun list =>
                (read slots initial result).bind fun start =>
                  (regionLaw grade slots (next + 1) region (.product element result) result).map
                    fun step => iterateLaw grade list start step
          | _ => none
      | .uniform, _, _, _ | .categorical, _, _, _ | .codeCase, _, _, _ | .vmap, _, _, _
      | .loop, _, _, _ | .listIterate, _, _, _ => none
      | mnemonic, operands, result, regions =>
          (opValue slots next (.mk mnemonic operands result attributes regions)).map fun value =>
            QuasiBorel.Hom.comp (Laws.unit grade _) value
termination_by op => 2 * op.size
decreasing_by
  all_goals
    subst h
    simp only [Op.size_eq, Region.sizes, Region.size_eq] at *
    omega

/-- A code region's law at its block argument, read at the level it yields. -/
noncomputable def regionLaw (grade : Grade) (slots : Slots) (next : Nat) (region : Region)
    (argument result : Ty) :
    Option (QuasiBorel.Hom (environment (argument :: context slots)) (laws grade (space result))) :=
  opsLaw grade (⟨next, argument, none⟩ :: slots) (next + 1) region.body
    fun final _ => (read final region.result result).map fun value =>
      QuasiBorel.Hom.comp (Laws.unit grade _) value
termination_by 2 * region.size
decreasing_by
  all_goals
    simp only [Region.size_eq] at *
    omega

/-- A list of operations, then a continuation at the slots and level they end
at. Each operation's law is bound into the rest. -/
noncomputable def opsLaw {codomain : QuasiBorel.Space randomSource} (grade : Grade)
    (slots : Slots) (next : Nat) :
    List Op →
      ((final : Slots) → Nat →
        Option (QuasiBorel.Hom (environment (context final)) (laws grade codomain))) →
      Option (QuasiBorel.Hom (environment (context slots)) (laws grade codomain))
  | [], continuation => continuation slots next
  | op :: rest, continuation =>
      (opLaw grade slots next op).bind fun source =>
        (opsLaw grade (Slot.of next op :: slots) (next + op.levels) rest continuation).map
          fun run =>
            Laws.bindContext grade source
              (QuasiBorel.Hom.comp run (QuasiBorel.Space.swap _ _))
termination_by ops => 2 * Op.sizes ops + 1
decreasing_by
  all_goals
    simp only [Op.sizes_cons] at *
    have positive := Op.size_positive op
    omega

end

end Law

/-! ### A module -/

/-- A closed module's law over the value its entry region yields. The entry
takes no block argument and its body starts at level one, as in `runModule`. It
is s-finite, because a loop that exhausts its budget loses its mass. -/
noncomputable def Module.law (result : Ty) (module : Module) :
    Option (QuasiBorel.Hom (environment []) (laws .sfin (space result))) :=
  match module.entry.argument with
  | some _ => none
  | none =>
      Law.opsLaw .sfin [] 1 module.entry.body fun final _ =>
        (Law.read final module.entry.result result).map fun value =>
          QuasiBorel.Hom.comp (Laws.unit .sfin _) value

/-- An open module's law at its one argument, which takes level one, as in
`runModuleAt`. -/
noncomputable def Module.lawAt (argument result : Ty) (module : Module) :
    Option (QuasiBorel.Hom (environment [argument]) (laws .sfin (space result))) :=
  match module.entry.argument with
  | none => none
  | some _ => Law.regionLaw .sfin [] 1 module.entry argument result

end RePPL.Choir
