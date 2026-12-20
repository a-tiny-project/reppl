module
import RePPL.Inference.Core.Tactic.LoadFault
import RePPL.Ch.Meaning.Safe.TacticAttr

public import RePPL.Ch.Syntax.Core
public import RePPL.Execution.Tables.TableRequests
public import RePPL.Inference.Exact.Blocks.TableBlock
public import RePPL.Choir.Lower
public import RePPL.Choir.Writer.Written
public import RePPL.Execution.RawTrace
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Match.MatcherInfo
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Match.MatcherInfo
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Tables.SourcePlan

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.FirstOrder.MemoCache RePPL.Ch.Meaning.FirstOrder.MemoProduct RePPL.Ch.Meaning.FirstOrder.ProductRead RePPL.Ch.Meaning.FirstOrder.Values RePPL.Ch.Meaning.Fix.StateLoop RePPL.Ch.Meaning.Fold.Rule RePPL.Ch.Meaning.Measurable.Evidence RePPL.Ch.Meaning.Retry.BoundedAttempt RePPL.Ch.Meaning.Retry.Kernel RePPL.Ch.Meaning.Retry.Rule RePPL.Ch.Meaning.Retry.Within RePPL.Ch.Meaning.Retry.WithinKernel RePPL.Ch.Meaning.Rewrite RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe.Cast RePPL.Ch.Meaning.Safe.Compare RePPL.Ch.Meaning.Safe.Equations RePPL.Ch.Meaning.Safe.FirstOrder RePPL.Ch.Meaning.Safe.List RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Safe.Normalize RePPL.Ch.Meaning.Safe.Promote RePPL.Ch.Meaning.Safe.Region RePPL.Ch.Meaning.Safe.Relation RePPL.Ch.Meaning.Safe.Rules RePPL.Ch.Meaning.Safe.Substitution RePPL.Ch.Meaning.Safe.TacticAttr RePPL.Ch.Meaning.Safe.Values RePPL.Ch.Meaning.Space.Atoms RePPL.Ch.Meaning.Space.Countable RePPL.Ch.Meaning.Space.Laws RePPL.Ch.Meaning.Space.Memo RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.Space.Operations RePPL.Ch.Meaning.Space.Primitive RePPL.Ch.Meaning.Space.Relation RePPL.Ch.Meaning.Space.Renaming RePPL.Ch.Meaning.Space.Support RePPL.Ch.Meaning.Space.Tensor RePPL.Ch.Meaning.Space.Traversal RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Space.Values RePPL.Ch.Surface.Derived.BoundedAttempt RePPL.Ch.Surface.Derived.Fold RePPL.Ch.Surface.Derived.Retry RePPL.Ch.Surface.Derived.RetryWithin RePPL.Ch.Meaning.Space.Comparison RePPL.Inference.Core.Agreement RePPL.Inference.Core.Answer RePPL.Inference.Core RePPL.Inference.Core.Guarantee RePPL.Inference.Core.Law RePPL.Inference.Core.Request RePPL.Inference.Core.RequestMetadata RePPL.Inference.Core.RequestMetadata.State RePPL.Inference.Core.Tactic.LoadFault
open RePPL.Inference.Exact.Enumerate RePPL.Choir.Dialect RePPL.Choir.Lower.Fusion RePPL.Choir.Lower RePPL.Choir.Lower.Fragment

structure SourceTablePlan (context : Ctx) (ty : Ty) where
  grade : Grade
  source : Code context grade ty
  environment : FirstOrderContext context
  result : FirstOrder ty
  total : ty.total = true
  accumulator : Val context (Walk.Accum ListOps.listCarrier ty)
  emits : Walk.Emits ListOps.listCarrier source accumulator

def SourceTablePlan.table {context : Ctx} {ty : Ty} (plan : SourceTablePlan context ty) :
    Val context (Ty.list (.product ty (.real .nonneg))) :=
  Walk.startCode ListOps.listCarrier plan.accumulator

structure SourceTableRequest (context : Ctx) (ty : Ty) where
  kind : TableRequests.InitialRequest
  test : Val (ty :: context) (.real .nonneg)
  testPure : Core.Pure test

def SourceTableRequest.resultTy {context : Ctx} {ty : Ty}
    (request : SourceTableRequest context ty) : Ty :=
  match request.kind with
  | .rows => .list (.product ty (.real .nonneg))
  | .mass | .integral => .real .nonneg
  | .summary =>
      .product (.list (.product ty (.real .nonneg))) (.product (.real .nonneg) (.real .nonneg))

def SourceTableRequest.body {context : Ctx} {ty : Ty} (request : SourceTableRequest context ty) :
    Val (Ty.list (.product ty (.real .nonneg)) :: context) request.resultTy := by
  cases observed : request.kind with
  | rows =>
      simpa only [SourceTableRequest.resultTy, observed] using (ch% rows ⊢ rows : Val
        (Ty.list (.product ty (.real .nonneg)) :: context) (Ty.list (.product ty (.real .nonneg))))
  | mass =>
      simpa only [SourceTableRequest.resultTy, observed] using (Discrete.expectCode
        Inference.Exact.Blocks.TableBlock.TableCertificate.one (ty := ty) (context := context))
  | integral =>
      simpa only [SourceTableRequest.resultTy, observed] using (Discrete.expectCode request.test)
  | summary =>
      simpa only [SourceTableRequest.resultTy, observed] using (ch% rows ⊢ (rows,
        (Discrete.expectCode Inference.Exact.Blocks.TableBlock.TableCertificate.one, Discrete.expectCode request.test)) :
        Val (Ty.list (.product ty (.real .nonneg)) :: context)
          (.product (Ty.list (.product ty (.real .nonneg)))
            (.product (.real .nonneg) (.real .nonneg))))

def SourceTableRequest.code {context : Ctx} {ty : Ty} (request : SourceTableRequest context ty)
    (plan : SourceTablePlan context ty) : Val context request.resultTy :=
  ch% let rows := plan.table; request.body

inductive SourceModuleOf [Fusions] : {context : Ctx} → {ty : Ty} →
    SourceTablePlan context ty → SourceTableRequest context ty → Module → Prop where
  | closed {ty : Ty} {plan : SourceTablePlan [] ty} {request : SourceTableRequest [] ty}
      {module : Module} (fuel : Nat) :
      lowerWithinResult fuel (.ret (request.code plan)) = .ok module → SourceModuleOf plan request module
  | unary {argument ty : Ty} {plan : SourceTablePlan [argument] ty}
      {request : SourceTableRequest [argument] ty} {module : Module} (fuel : Nat) :
      lowerWithinAtResult fuel (.ret (request.code plan)) = .ok module → SourceModuleOf plan request module

inductive SourceArgument : Ctx → Ty → Prop where
  | closed : SourceArgument [] .unit
  | unary (argument : Ty) : SourceArgument [argument] argument

structure ModuleTableSite where
  fuel : Nat
  scope : List Nat
  firstLevel : Nat
  functionValue : Nat
  tableValue : Nat
  applicationValue : Nat
  operationIndex : Nat
  deriving DecidableEq, Repr

def sourceTableSite [Fusions] {context : Ctx} {ty : Ty} (plan : SourceTablePlan context ty)
    (request : SourceTableRequest context ty) (fuel : Nat) (scope : List Nat) (first : Nat) :
    ModuleTableSite :=
  let function := emitUnchecked fuel (Val.lam request.body) scope first
  let table := emitUnchecked fuel plan.table scope function.2.2
  ⟨fuel, scope, first, function.1, table.1, table.2.2, function.2.1.length + table.2.1.length⟩

def TableApplicationAt (module : Module) (site : ModuleTableSite) (result : Ty) : Prop :=
  module.entry.body[site.operationIndex]? =
    some (.mk .app [site.functionValue, site.tableValue] result [] [])

theorem sourceTableSite_moduleOf [Fusions] {ty : Ty} (plan : SourceTablePlan [] ty)
    (request : SourceTableRequest [] ty) (fuel : Nat) :
    TableApplicationAt (moduleOf fuel (.ret (request.code plan)))
      (sourceTableSite plan request fuel [] 1) request.resultTy := by
  simp [TableApplicationAt, sourceTableSite, moduleOf, SourceTableRequest.code, choir_emit,
    Region.body]
  rw [Nat.add_comm 1]
  simp

inductive LoweringSiteOf [Fusions] : {context : Ctx} → {ty : Ty} → SourceTablePlan context ty →
    SourceTableRequest context ty → Module → ModuleTableSite → Prop where
  | closed {ty : Ty} {plan : SourceTablePlan [] ty} {request : SourceTableRequest [] ty}
      {module : Module} (fuel : Nat) :
      Lowerable (Code.ret (request.code plan)) = true →
      lowerWithinResult fuel (.ret (request.code plan)) = .ok module →
      TableApplicationAt module (sourceTableSite plan request fuel [] 1) request.resultTy →
      LoweringSiteOf plan request module (sourceTableSite plan request fuel [] 1)
  | unary {argument ty : Ty} {plan : SourceTablePlan [argument] ty}
      {request : SourceTableRequest [argument] ty} {module : Module} (fuel : Nat) :
      Lowerable (Code.ret (request.code plan)) = true →
      lowerWithinAtResult fuel (.ret (request.code plan)) = .ok module →
      TableApplicationAt module (sourceTableSite plan request fuel [1] 2) request.resultTy →
      LoweringSiteOf plan request module (sourceTableSite plan request fuel [1] 2)

inductive QueryRole where
  | mass
  | integral
  deriving DecidableEq, Repr

def SourceTableRequest.queryTest {context : Ctx} {ty : Ty}
    (request : SourceTableRequest context ty) : QueryRole → Val (ty :: context) (.real .nonneg)
  | .mass => Inference.Exact.Blocks.TableBlock.TableCertificate.one
  | .integral => request.test

structure ModuleQuerySite where
  role : QueryRole
  scope : List Nat
  firstLevel : Nat
  resultValue : Nat
  operationIndex : Nat
  operations : List Op

def sourceQuerySite [Fusions] {context : Ctx} {ty : Ty} (request : SourceTableRequest context ty)
    (site : ModuleTableSite) (role : QueryRole) : ModuleQuerySite :=
  let scope := (site.functionValue + 1) :: site.scope
  let first := site.functionValue + 2
  let mass := emitUnchecked site.fuel (Discrete.expectCode (request.queryTest .mass)) scope first
  let summaryIntegral := match request.kind, role with
    | .summary, .integral => true
    | _, _ => false
  let start := if summaryIntegral then mass.2.2 else first
  let code := emitUnchecked site.fuel (Discrete.expectCode (request.queryTest role)) scope start
  ⟨role, scope, start, code.1, if summaryIntegral then mass.2.1.length else 0, code.2.1⟩

def QueryEmissionAt (module : Module) (query : ModuleQuerySite) : Prop :=
  ∃ operation region,
    module.entry.body[0]? = some operation ∧
      operation.mnemonic = .lam ∧
      operation.regions[0]? = some region ∧
      (region.body.drop query.operationIndex).take query.operations.length = query.operations

structure TargetStageBinding (source : ModuleTableSite) (target : Storage.TargetKey) where
  stageSite : Nat
  marker : RawTrace.OperationRef
  rootValue : Nat

structure TargetConsumerBinding (source : ModuleTableSite) (target : Storage.TargetKey) where
  creation : RawTrace.OperationRef
  application : RawTrace.OperationRef
  functionValue : Nat
  captureType : Ty

structure TargetQueryBinding (source : ModuleQuerySite) (target : Storage.TargetKey) where
  begin : RawTrace.OperationRef
  completed : RawTrace.OperationRef
  materialize : RawTrace.OperationRef
  callback : RawTrace.OperationRef
  capture : RawTrace.OperationRef
  captureType : Ty
  callbackValue : Nat

end RePPL.Execution.Tables.SourcePlan

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
