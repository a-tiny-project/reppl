module

public import RePPL.Choir.Semantics.Symbolic.Eval
public import RePPL.Choir.Semantics.Control
public import RePPL.Ch.Exact.Table.Categorical
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Semantics.Symbolic.Run

open RePPL.Ch RePPL.Ch.Syntax.Type

def _root_.RePPL.Choir.Semantics.Symbolic.Value.Store.freeze (prior current : Value.Store)
    (next : Nat) : Value.Store :=
  fun level =>
    if level < next then prior level
    else (current level).bind fun entry => entry.reify.bind Value.Entry.embed

@[runtime_only] def ordinary (store : Value.Store) (next : Nat) (operation : Dialect.Op) :
    Option Value.Entry :=
  (Eval.evalOp store next operation).bind Convert.leaf?

mutual

@[runtime_only] def runOps (store : Value.Store) (next : Nat) (operations : List Dialect.Op)
    (cut : Control.UniformCut := .first) : Option (Exact.Table Value.Store) :=
  match operations with
  | [] => some (Exact.Table.dirac store)
  | raw@(.mk .uniform [] result _ []) :: rest =>
      match Control.runResult result with
      | .uniform =>
          match separated : cut.split rest with
          | none => none
          | some (before, terminator, after) =>
              do
                let boundary := next + 1 + Dialect.Op.levelsOf before
                let tree ← Eval.evalOps
                  (store.set next ⟨.real .unitInterval, .inr Draw.Affine.draw⟩) (next + 1) before
                let ended ← tree.bindM fun current =>
                  (Eval.evalOp current boundary terminator).map fun answers =>
                    answers.map fun entry => current.set boundary entry
                let table ← Draw.Decision.integrate (.rat 0) (.rat 1)
                  (ended.map fun current => store.freeze current next)
                Exact.Table.Bind.bindTable? table fun final => runOps (cut := cut) final (boundary + 1) after
      | _ =>
          (ordinary store next raw).bind fun entry =>
            runOps (cut := cut) (store.set next entry) (next + raw.levels) rest
  | raw@(.mk .categorical [weights] result _ []) :: rest =>
      match Control.runResult result with
      | .categorical count =>
          do
            let table ← store.read weights (.tensor [count] (.real .nonneg))
            let concrete ← Convert.reify (.tensor [count] (.real .nonneg)) table
            let law ← Exact.Table.Categorical.categoricalTable? count concrete
            Exact.Table.Bind.bindTable? law fun lane =>
              runOps (cut := cut) (store.set next ⟨.index [count], lane⟩) (next + 1) rest
      | _ =>
          (ordinary store next raw).bind fun entry =>
            runOps (cut := cut) (store.set next entry) (next + raw.levels) rest
  | .mk .codeCase [scrutinee] result _ [onLeft, onRight] :: rest =>
      match (onLeft.argument, onRight.argument) with
      | (some left, some right) =>
          (store.read scrutinee (.sum left right)).bind fun value =>
            (match value with
              | .inl value => runRegion (cut := cut) store (next + 1) onLeft ⟨left, value⟩ result
              | .inr value =>
                  runRegion (cut := cut) store (next + 1 + onLeft.levels) onRight ⟨right, value⟩ result).bind
              fun measure =>
                Exact.Table.Bind.bindTable? measure fun answer =>
                  runOps (cut := cut) (store.set next ⟨result, answer⟩)
                    (next + (1 + onLeft.levels + onRight.levels)) rest
      | _ => none
  | raw@(.mk .vmap [values] result _ [region]) :: rest =>
      match Control.runResult result with
      | .vmap shape element =>
          match region.argument with
          | none => none
          | some argument =>
              (store.read values (.tensor shape argument)).bind fun table =>
                (Shape.product Exact.Table.Algebra.tableReturn Exact.Table.Algebra.tableBind shape
                    fun index =>
                      runRegion (cut := cut) store (next + 1) region ⟨argument, table index⟩ element).bind
                  fun measure =>
                    Exact.Table.Bind.bindTable? measure fun answer =>
                      runOps (cut := cut) (store.set next ⟨.tensor shape element, answer⟩)
                        (next + (1 + region.levels)) rest
      | _ =>
          (ordinary store next raw).bind fun entry =>
            runOps (cut := cut) (store.set next entry) (next + raw.levels) rest
  | .mk .stateLoop [initial] result attributes [region] :: rest =>
      match Control.boundOf attributes, region.argument with
      | some bound, some state =>
          (store.read initial state).bind fun start =>
            (Exact.Table.stateWithin?
                (fun current =>
                  runRegion (cut := cut) store (next + 1) region ⟨state, current⟩ (.sum state result))
                bound start).bind
              fun measure =>
                Exact.Table.Bind.bindTable? measure fun answer =>
                  runOps (cut := cut) (store.set next ⟨result, answer⟩) (next + (1 + region.levels)) rest
      | _, _ => none
  | raw@(.mk .dataChain _ _ _ regions) :: rest =>
      (DataChain.decode store.reify raw).bind fun decoded =>
        (decoded.operation.eval (fun _ => true) (fun _ => true) (fun site region argument result =>
              if member : region ∈ regions then do
                let symbolic ← Value.Entry.embed argument
                let measure ← runRegion (cut := cut) store (next + 1 + decoded.operation.spec.regionOffset site)
                  region symbolic result
                Exact.Table.Bind.bindTable? measure fun answer =>
                  (Convert.reify result answer).map Exact.Table.dirac
              else none) store.reify).bind fun measure =>
                Exact.Table.Bind.bindTable? measure fun answer => do
                  let symbolic ← Convert.embed decoded.operation.spec.state answer
                  runOps (cut := cut) (store.set next ⟨decoded.operation.spec.state, symbolic⟩)
                    (next + raw.levels) rest
  | raw@(.mk .shapeChain [initial, captures] state [] [region]) :: rest =>
      match region.argument with
      | some (.product _ (.product element _)) =>
          ((Data.positionsAt Dialect.carrier (.list element)).bind
              (Convert.embed (.list element))).bind fun list =>
            (DataChain.decode (store.set next ⟨.list element, list⟩).reify
                (.mk .dataChain [next, initial, captures] state [] [region])).bind fun decoded =>
              (decoded.operation.eval (fun _ => true) (fun _ => true)
                  (fun site chosen argument result =>
                    if member : chosen ∈ [region] then do
                      let symbolic ← Value.Entry.embed argument
                      let measure ← runRegion (cut := cut) (store.set next ⟨.list element, list⟩)
                        (next + 1 + decoded.operation.spec.regionOffset site) chosen symbolic
                        result
                      Exact.Table.Bind.bindTable? measure fun answer =>
                        (Convert.reify result answer).map Exact.Table.dirac
                    else none)
                  (store.set next ⟨.list element, list⟩).reify).bind fun measure =>
                Exact.Table.Bind.bindTable? measure fun answer => do
                  let symbolic ← Convert.embed decoded.operation.spec.state answer
                  runOps (cut := cut) (store.set next ⟨decoded.operation.spec.state, symbolic⟩)
                    (next + raw.levels) rest
      | _ => none
  | .mk .fail [] _ _ [] :: _ => some 0
  | op :: rest =>
      (ordinary store next op).bind fun entry =>
        runOps (cut := cut) (store.set next entry) (next + op.levels) rest
termination_by 2 * Dialect.Op.sizes operations + 1
decreasing_by
  all_goals
    simp only [Dialect.Op.sizes_cons, Dialect.Op.size_eq, Dialect.Region.sizes] at *
    first
      | (have smaller := cut.sizes rest separated; omega)
      | omega
      | (simp only [Dialect.Region.size_eq, Dialect.Region.body] at *; omega)
      | (have positive := Dialect.Op.size_positive op; omega)
      | (have bounded := DataChain.region_size_le member; omega)
      | (have bounded := DataChain.region_size_le member
         simp only [Dialect.Region.sizes] at bounded
         omega)

@[runtime_only] def runRegion (store : Value.Store) (next : Nat) (region : Dialect.Region)
    (argument : Value.Entry) (result : Ty) (cut : Control.UniformCut := .first) :
    Option (Exact.Table (Value result)) :=
  (runOps (cut := cut) (store.set next argument) (next + 1) region.body).bind fun measure =>
    Exact.Table.Bind.bindTable? measure fun final =>
      (final.read region.result result).map Exact.Table.dirac
termination_by 2 * region.size
decreasing_by
  all_goals
    simp only [Dialect.Region.size_eq] at *
    omega

end

@[runtime_only] def runModule (result : Ty) (module : Dialect.Module)
    (cut : Control.UniformCut := .first) :
    Option (Exact.Table (Dialect.Value result)) :=
  match module.entry.argument with
  | some _ => none
  | none =>
      (runOps (cut := cut) Value.Store.empty 1 module.entry.body).bind fun measure =>
        Exact.Table.Bind.bindTable? measure fun final =>
          ((final.read module.entry.result result).bind (Convert.reify result)).map
            Exact.Table.dirac

@[runtime_only] def runModuleAt (result : Ty) (module : Dialect.Module)
    (argument : Dialect.Value.Entry) (cut : Control.UniformCut := .first) :
    Option (Exact.Table (Dialect.Value result)) :=
  match module.entry.argument with
  | none => none
  | some _ =>
      do
        let symbolic ← Value.Entry.embed argument
        let measure ← runRegion (cut := cut) Value.Store.empty 1 module.entry symbolic result
        Exact.Table.Bind.bindTable? measure fun value =>
          (Convert.reify result value).map Exact.Table.dirac

end RePPL.Choir.Semantics.Symbolic.Run

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
