module

public import Lean.Elab.SyntheticMVars
public import RePPL.Ch.Surface.Leaf
public import RePPL.Ch.Surface.Reflect
public meta import RePPL.Ch.Surface.Leaf
public meta import RePPL.Ch.Surface.Reflect
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! Numeral spellings in Church code.

A numeral spelling means the exact rational it spells, at the type its position
expects. This module reads a spelling from the source and says what it is at
each type: `numberSpelling?` reads the rational, and `numeralReading` names the
value form and its carrier at an expected type's head, or the set of rationals
that type holds when the value lies outside it. Each carrier term comes from
`ToExpr`, so no Lean arithmetic runs. `Surface.numberLiteral?` builds the value
from the reading.

Where no type constrains a spelling, it is `ℝ`, whichever way it is written.
-/

set_option autoImplicit false

namespace RePPL.Ch.Surface.Numeral

open Lean Elab Term Meta

/-- The most significant digits a numeral spelling may write, and the largest
power of ten its exponent may shift by. Seventeen digits spell every binary64
value. The bound is a cost bound: the reader computes the power of ten
exactly, and the literal's numerator and denominator are the terms the kernel
checks and the olean stores, so both grow with every digit. -/
def spellingDigits : Nat := 18

/-- A spelling visits at most 64 syntax nodes in total. Together with the
per-token digit and exponent bounds, this bounds rational payload growth and
keeps recursive fractions from bypassing the surface's nesting bound. -/
def spellingNodes : Nat := 64

/-- The exact rational a numeral spelling names, read from the source: a
natural, a decimal or scientific numeral, a fraction of two spellings, or a
negated or parenthesized one. Lean parses `-1/2` as `(-1)/2`, so a numerator
carries its sign. `none` when the syntax is no spelling, and the offending
part with its refusal when a spelling exceeds its resource bounds or a
fraction divides by zero. Both children spend the same total node budget. -/
def numberSpelling? (stx : Syntax) : Option (Except (Syntax × String) Rat) :=
  let rec read (fuel : Nat) (stx : Syntax) (remaining : Nat) :
      Option (Except (Syntax × String) (Rat × Nat)) := do
    guard (stx.isNatLit?.isSome || stx.isScientificLit?.isSome ||
      stx.getKind == ``Parser.Term.paren || stx.getKind == `«term-_» ||
      stx.getKind == `«term_/_»)
    let fuel + 1 := fuel | return .error (stx,
      s!"exceeds {spellingNodes} syntax nodes, the most a λCh numeral spelling reads")
    let remaining + 1 := remaining | return .error (stx,
      s!"exceeds {spellingNodes} syntax nodes, the most a λCh numeral spelling reads")
    let bound := 10 ^ spellingDigits
    let tooLong := s!"writes more than {spellingDigits} digits, the most a λCh literal spells"
    if let some value := stx.isNatLit? then
      return if value < bound then .ok (value, remaining) else .error (stx, tooLong)
    else if let some (mantissa, sign, exponent) := stx.isScientificLit? then
      return if bound ≤ mantissa then .error (stx, tooLong)
        else if spellingDigits < exponent then
          .error (stx, s!"shifts by more than {spellingDigits} powers of ten, the most a λCh \
            literal spells")
        else .ok (OfScientific.ofScientific mantissa sign exponent, remaining)
    else if stx.getKind == ``Parser.Term.paren then read fuel (stx.getArg 1) remaining
    else if stx.getKind == `«term-_» then
      (read fuel (stx.getArg 1) remaining).map (·.map fun (value, remaining) => (-value, remaining))
    else do
      let numerator ← read fuel (stx.getArg 0) remaining
      match numerator with
      | .error reason => return .error reason
      | .ok (numerator, rest) =>
        let denominator ← read fuel (stx.getArg 2) rest
        return do
          let (denominator, rest) ← denominator
          if denominator == 0 then throw (stx, "divides by zero")
          return (numerator / denominator, rest)
  (read spellingNodes stx spellingNodes).map (·.map Prod.fst)

/-- A fraction spelling, perhaps parenthesized or negated. -/
partial def isFraction (stx : Syntax) : Bool :=
  stx.getKind == `«term_/_» ||
    ((stx.getKind == ``Parser.Term.paren || stx.getKind == `«term-_») && isFraction (stx.getArg 1))

/-- A spelling as its source text, so a refusal quotes `1/2` on one line rather
than the pretty printer's layout of it. -/
def spelled (stx : Syntax) : MessageData :=
  match stx.getSubstring? (withLeading := false) (withTrailing := false) with
  | some text => m!"{text.toString}"
  | none => m!"{stx}"

inductive NumeralReading where
  | inject (form carrier : Expr)
  | coordinate (coordinate : Nat)
  | tensor
  | outside (domain : String) (hint : String)

def numeralReading (stx : Syntax) (value : Rat) (ty : Expr) : NumeralReading := Id.run do
  if let some domain := Leaf.realDomain? ty then
    if h : domain.HoldsRat value = true then
      return .inject (mkApp2 (Lean.mkConst ``Syntax.Core.LiteralForm.real)
        (Lean.mkConst ``Syntax.Core.LiteralPlace.top) (toExpr domain)) (toExpr (⟨value, h⟩ : Syntax.Type.Domain.RatIn domain))
    return .outside (Leaf.domainDescription domain) ""
  match ty.getAppFn.constName? with
  | some ``Syntax.Type.Ty.nat | some ``Syntax.Type.Ty.index =>
      if value.den == 1 && 0 ≤ value then return .coordinate value.num.toNat
      return .outside "the natural numbers" <| if isFraction stx && value.den != 1 then
        " For ℕ division, write `Nat.div` in a Lean term." else ""
  | some ``Syntax.Type.Ty.tensor => return .tensor
  | _ => return .outside "no numbers" ""

/-- Refuse `value`, which `stx` spells, at the type printed `ty`, which holds
`domain`. Each refusal states the exact rational and the set. -/
def throwNumeral {α : Type} (stx : Syntax) (value : Rat) (ty : MessageData) (domain : String)
    (hint : String := "") : TermElabM α :=
  throwErrorAt stx m!"`{spelled stx}` is the rational {toString value}, and `{ty}` holds \
    {domain}.{hint}"

/-- Refuse a numeral ascribed to a Lean `Fin` that holds no such coordinate. Lean
reads `(4 : Fin 3)` modulo the extent, so the term would be 1, which is not what it
spells. -/
def refuseWrappedCoordinate (stx : Syntax) (type : Expr) : TermElabM Unit := do
  unless stx.getKind == ``Parser.Term.typeAscription do return
  let (``Fin, #[extent]) := type.getAppFnArgs | return
  let some (.ok value) := numberSpelling? (stx.getArg 1) | return
  let some size ← (evalNat extent).run | return
  unless value.den == 1 && 0 ≤ value && value.num.toNat < size do
    throwNumeral (stx.getArg 1) value m!"{type}" s!"the naturals below {size}"

/-- The coordinate `coordinate` of `Fin extent`, whose bound `size` the kernel
checks by `Nat.ble`. -/
def coordinateTerm (extent : Expr) (coordinate size : Nat) : Expr :=
  mkApp3 (Lean.mkConst ``Fin.mk) extent (toExpr coordinate) (Reflect.natLe (coordinate + 1) size)

/-- A rank-one index's coordinate, packed as the literal carrier shared by
scalar indices and rank-zero tensors of indices. -/
def indexCarrier? (stx : Syntax) (value : Rat) (coordinate : Nat) (expected : Expr)
    (rankOne? : Expr → MetaM (Option Expr)) (ppTy : Expr → MetaM MessageData) :
    TermElabM (Option Expr) := do
  let (``Syntax.Type.Ty.index, #[shape]) := expected.getAppFnArgs | return none
  let some extent ← rankOne? shape | throwNumeral stx value (← ppTy expected) "no numbers"
  let some size ← (evalNat (← instantiateMVars extent)).run | return none
  unless coordinate < size do
    throwNumeral stx value (← ppTy expected) s!"the naturals below {size}"
  return some (← mkAppM ``Prod.mk #[coordinateTerm extent coordinate size, Lean.mkConst ``Unit.unit])

/-- The number `stx` spells at the expected type, as `numeralReading` reads it,
in context `ctx`, and `ℝ` where no type is expected. `none` where `stx` is no spelling, and at a rank-one index
whose extent is not a numeral, which the escape reads. The surface supplies
`literalAt?`, which reads Lean data at an index or tensor type, `rankOne?`, the
one extent of a rank-one shape, and `ppTy`. -/
def numberLiteral? (ctx : Expr) (stx : Syntax) (expected? : Option Expr)
    (literalAt? : Expr → Expr → Expr → MetaM (Option (Expr × Expr)))
    (rankOne? : Expr → MetaM (Option Expr)) (ppTy : Expr → MetaM MessageData) :
    TermElabM (Option (Expr × Expr)) := do
  let some spelling := numberSpelling? stx | return none
  let value ← match spelling with
    | .ok value => pure value
    | .error (part, reason) => throwErrorAt part "`{spelled part}` {reason}"
  let default := Leaf.realType .all
  let expected ← match expected? with
    | some ty => do
      let ty ← whnfR (← instantiateMVars ty)
      pure (if ty.isMVar then default else ty)
    | none => pure default
  let inject (form carrier : Expr) : TermElabM (Option (Expr × Expr)) := do
    return some (← mkAppOptM ``Syntax.Core.Val.literal #[some ctx, some expected, some form, some carrier], expected)
  match numeralReading stx value expected with
  | .inject form carrier => inject form carrier
  | .coordinate coordinate =>
    unless expected.isAppOf ``Syntax.Type.Ty.index do
      return ← inject (mkApp (Lean.mkConst ``Syntax.Core.LiteralForm.nat) (Lean.mkConst ``Syntax.Core.LiteralPlace.top)) (toExpr coordinate)
    let some carrier ← indexCarrier? stx value coordinate expected rankOne? ppTy | return none
    literalAt? carrier (← inferType carrier) expected
  | .tensor =>
    let (``Syntax.Type.Ty.tensor, #[shape, element]) := expected.getAppFnArgs | unreachable!
    unless (← whnfR shape).isAppOf ``List.nil do
      throwNumeral stx value (← ppTy expected) "no numbers"
    let element ← whnfR element
    let carrier? ← match numeralReading stx value element with
      | .inject _ carrier => pure (some carrier)
      | .coordinate coordinate =>
        if element.isAppOf ``Syntax.Type.Ty.index then
          indexCarrier? stx value coordinate element rankOne? ppTy
        else pure (some (toExpr coordinate))
      | .outside domain hint => throwNumeral stx value (← ppTy expected) domain hint
      | _ => throwNumeral stx value (← ppTy expected) "no numbers"
    let some carrier := carrier? | return none
    if let some literal ← literalAt? carrier (← inferType carrier) expected then
      return some literal
    throwNumeral stx value (← ppTy expected) "no numbers"
  | .outside domain hint => throwNumeral stx value (← ppTy expected) domain hint

/-- Read a Lean escape at its carrier hint, unifying annotation placeholders
before instance synthesis. The term is elaborated once. Its type must already be
that carrier: this check adds no coercion. A term of another type comes back
with the mismatch, and the escape reads it as its guarded retry without
elaborating it again. -/
def elabLiteralTerm (stx : Syntax) (hint : Expr) : TermElabM (Expr × Option Exception) :=
  withRef stx do
    let term ← elabTerm stx (some hint)
    let type ← inferType term
    if ← isDefEq type hint then return (term, none)
    try throwTypeMismatchError none hint type term
    catch mismatch => return (term, some mismatch)

/-- Refuse a Lean term that the escape read only after its carrier hint
`hint` failed with `hinted`, and whose reading is not the type printed `ty`. -/
def throwRetried {α : Type} (stx : Syntax) (ty : MessageData) (hint : Expr) (hinted : Exception) :
    TermElabM α :=
  throwErrorAt stx "`{ty}` reads a Lean `{hint}` here, and this term is not one:\
    {indentD hinted.toMessageData}"

/-- The refusal for a numeral spelling ascribed to a Lean carrier that has no
numerals, as in `(3/4 : NNRat)`. It names the λCh type whose carrier that is,
which reads the spelling. A carrier with numerals, as in `(-3 : Rat)`, is
refused nothing. `literalType?` gives a carrier's literal form, and `ppTy`
prints a λCh type. -/
def carrierAscription? (stx : Syntax) (literalType? : Expr → MetaM (Option Expr))
    (ppTy : Expr → MetaM MessageData) : TermElabM (Option MessageData) := withoutModifyingState do
  unless stx.getKind == ``Parser.Term.typeAscription && (stx.getArg 3).getNumArgs == 1 do
    return none
  let body := stx.getArg 1
  unless (numberSpelling? body).isSome do return none
  let annotation := (stx.getArg 3).getArg 0
  let some carrier ← observing? (withoutErrToSorry (elabType annotation)) | return none
  if (← instantiateMVars carrier).hasExprMVar then return none
  let some kind ← literalType? carrier | return none
  -- Lean logs a missing numeral instance rather than throwing it, so the trial
  -- reads its own log.
  let elaborates ← withoutModifyingState do
    Core.resetMessageLog
    try
      let _ ← withoutErrToSorry (elabTermEnsuringType body carrier)
      synthesizeSyntheticMVarsNoPostponing
      return !(← MonadLog.hasErrors)
    catch _ => return false
  if elaborates then return none
  let (``Syntax.Core.LiteralForm, #[_, ty]) := (← whnfR (← inferType kind)).getAppFnArgs | return none
  let ty ← ppTy ty
  return some m!"`{annotation}` has no numerals. Write `({spelled body} : {ty})`, or \
    `{spelled body}` where `{ty}` is expected."

end RePPL.Ch.Surface.Numeral

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
