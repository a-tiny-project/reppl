module

public import RePPL.Choir.Lower
public import RePPL.Choir.Writer.Written
public import RePPL.Ch.Syntax.Type.Fold
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Match.MatcherInfo
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Match.MatcherInfo
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Accy.Region

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type

structure SourceSite where
  moduleName : String
  definitionName : String
  path : List Nat := []
  deriving DecidableEq, Repr

inductive WireLayout where
  | unit
  | booleanWord
  | naturalWord
  | realWord (domain : Domain)
  | coordinateWords (shape : Shape)
  | product (left right : WireLayout)
  | taggedSum (left right : WireLayout)
  | tensorDenseRowMajor (shape : Shape) (element : WireLayout)
  deriving DecidableEq, Repr

def portAlgebra :
    TyFold.Lazy.Algebra (fun _ => Option WireLayout) (fun _ => Unit) (fun _ => Unit) where
  unit := some .unit
  bool := some .booleanWord
  atom := none
  nat := some .naturalWord
  real := fun domain => some (.realWord domain)
  index := fun shape => some (.coordinateWords shape)
  product := fun _ _ left right => do return .product (← left ()) (← right ())
  sum := fun _ _ left right => do return .taggedSum (← left ()) (← right ())
  arrow := fun _ _ _ _ => none
  tensor := fun shape _ element => (element ()).map (.tensorDenseRowMajor shape)
  thunk := fun _ _ _ => none
  data := fun _ _ _ _ => none
  fieldsNil := ()
  fieldsCons := fun _ _ _ _ => ()
  listNil := ()
  listCons := fun _ _ _ _ => ()

def portLayout (ty : Ty) : Option WireLayout := TyFold.Lazy.walk portAlgebra ty

def portCompatible (ty : Ty) : Bool := (portLayout ty).isSome

structure Codec (ty : Ty) : Type where
  private mk ::
  layout : WireLayout
  derived : portLayout ty = some layout

@[no_expose] def Codec.check (ty : Ty) : Option (Codec ty) :=
  match derived : portLayout ty with
  | none => none
  | some layout => some ⟨layout, derived⟩

theorem Codec.compatible {ty : Ty} (codec : Codec ty) : portCompatible ty = true := by
  simp only [portCompatible, codec.derived, Option.isSome_some]

def Codec.typeKey {ty : Ty} (_ : Codec ty) : String := RePPL.Choir.Dialect.typeKey ty

def Codec.words {ty : Ty} (_ : Codec ty) : Nat := ty.lanes

def Codec.bytes {ty : Ty} (codec : Codec ty) : Nat := 8 * codec.words

inductive Port where
  | captures
  | argument
  | result
  deriving DecidableEq, Repr

def Port.name : Port → String
  | .captures => "captures"
  | .argument => "argument"
  | .result => "result"

inductive Refusal where
  | port (position : Port) (ty : Ty)
  | lowering (reason : Choir.Lower.LowerRefusal)
  deriving Repr

def Refusal.describe : Refusal → String
  | .port position ty =>
      s!"fragment-port-unsupported: {position.name} : {RePPL.Choir.Dialect.typeKey ty}"
  | .lowering reason => s!"fragment-lowering-refused: {reason.label}"

structure _root_.RePPL.Execution.Accy.Region [Choir.Lower.Fusion.Fusions] (captures argument result : Ty) where
  private mk ::
  site : SourceSite
  bound : Nat
  source : Code [.product captures argument] .prob result
  captureCodec : Codec captures
  argumentCodec : Codec argument
  resultCodec : Codec result
  module : Choir.Dialect.Module
  lowering : Choir.Lower.lowerWithinAtResult bound source = .ok module

@[no_expose] def select [Choir.Lower.Fusion.Fusions] {captures argument result : Ty}
    (site : SourceSite) (bound : Nat) (source : Code [.product captures argument] .prob result) :
    Except Refusal (Region captures argument result) := do
  let some captureCodec := Codec.check captures | throw (.port .captures captures)
  let some argumentCodec := Codec.check argument | throw (.port .argument argument)
  let some resultCodec := Codec.check result | throw (.port .result result)
  match lowered : Choir.Lower.lowerWithinAtResult bound source with
  | .error reason => throw (.lowering reason)
  | .ok module => return ⟨site, bound, source, captureCodec, argumentCodec, resultCodec, module, lowered⟩

theorem parts [Choir.Lower.Fusion.Fusions] {captures argument result : Ty}
    (region : Region captures argument result) :
    region.module.parts = (.product captures argument, result) := by
  have lowering := region.lowering
  cases prepared : RePPL.Choir.Dialect.Region.prepareRegions region.source with
  | error reason => simp [Choir.Lower.lowerWithinAtResult, prepared] at lowering
  | ok code =>
      by_cases compatible : Choir.Lower.Fragment.Lowerable code = true
      · simp [Choir.Lower.lowerWithinAtResult, prepared, compatible] at lowering
        rw [← lowering]
        rfl
      · simp [Choir.Lower.lowerWithinAtResult, prepared, compatible] at lowering

def signature [Choir.Lower.Fusion.Fusions] {captures argument result : Ty}
    (region : Region captures argument result) : Choir.Dialect.Signature :=
  region.module.signature

def outerMissing [Choir.Lower.Fusion.Fusions] {captures argument result : Ty}
    (region : Region captures argument result) : Bool :=
  Choir.Dialect.Signature.regionLoops region.module.entry

theorem signature_argument [Choir.Lower.Fusion.Fusions] {captures argument result : Ty}
    (region : Region captures argument result) :
    region.signature.argument = .product captures argument := by
  simp [signature, Choir.Dialect.Module.signature, region.parts]

theorem signature_answer [Choir.Lower.Fusion.Fusions] {captures argument result : Ty}
    (region : Region captures argument result) :
    region.signature.answer = if region.outerMissing then .sum .unit result else result := by
  simp only [signature, Choir.Dialect.Module.signature, region.parts, outerMissing]
  rfl

def write [Choir.Lower.Fusion.Fusions] {captures argument result : Ty}
    (region : Region captures argument result) (limits : Choir.Dialect.Limits) :
    Except Choir.Writer.Written.Refusal (Choir.Writer.Written region.signature) :=
  Choir.Writer.Written.admit limits region.signature region.module

end RePPL.Execution.Accy.Region

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
