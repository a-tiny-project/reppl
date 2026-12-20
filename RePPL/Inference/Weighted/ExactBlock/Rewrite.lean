module

public import RePPL.Api
public import RePPL.Inference.Exact.Sampling.RuntimeRows
public import RePPL.Inference.Exact.Sampling.RuntimeBoolean
public import RePPL.Inference.Exact.Blocks.TableBlock
public import RePPL.Inference.Weighted.Blocks.TableBlock
public import RePPL.Inference.Weighted.Balance
public import RePPL.Inference.Exact.Enumerate.Threshold
public import RePPL.Inference.Exact.Enumerate.Partition
public import RePPL.Ch.Meaning.Rewrite
public import RePPL.Inference.Core.Decompose.Registry
public meta import RePPL.Inference.Core.Decompose.Registry
public meta import RePPL.Meta.Invocation
meta import RePPL.Meta.Kernel
public meta import RePPL.Inference.Core.Tactic.Options
meta import Trust.Claim
public import RePPL.Inference.Weighted.Blocks.RuntimeBlock
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Match.MatcherInfo
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Match.MatcherInfo
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Weighted.ExactBlock.Rewrite

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space
open Ch.Meaning.Rewrite Exact.Requests Exact.Encoded RePPL.Inference.Exact.Enumerate RePPL.Inference.Exact.Enumerate.Walk RePPL.Inference.Exact.Enumerate.ListOps

variable {context : Ctx} {ty : Ty}


abbrev Drawn (context : Ctx) : Type := {ty : Ty} → Var context ty → Bool

def Drawn.below {bound : Ty} (own : Bool) (drawn : Drawn context) : Drawn (bound :: context)
  | _, .head => own
  | _, .tail boundVar => drawn boundVar

structure Summary where
  enumerable : Bool
  draws : Bool
  scores : Bool
  reads : Bool
  scoresDraw : Bool
  rows : Option Nat
  deriving Inhabited, Repr

namespace Summary

def value : Summary :=
  { enumerable := true, draws := false, scores := false, reads := false, scoresDraw := false,
    rows := some 1 }

def refused : Summary :=
  { enumerable := false, draws := false, scores := false, reads := true, scoresDraw := true,
    rows := none }

def reading (parts : List Summary) : Summary :=
  { value with reads := parts.any (·.reads) }

def seq (first next : Summary) : Summary :=
  { enumerable := first.enumerable && next.enumerable, draws := first.draws || next.draws,
    scores := first.scores || next.scores, reads := next.reads,
    scoresDraw := first.scoresDraw || next.scoresDraw,
    rows := do return (← first.rows) * (← next.rows) }

def choice (left right : Summary) : Summary :=
  { enumerable := left.enumerable && right.enumerable, draws := left.draws || right.draws,
    scores := left.scores || right.scores, reads := left.reads || right.reads,
    scoresDraw := left.scoresDraw || right.scoresDraw,
    rows := do return max (← left.rows) (← right.rows) }

def guarded (read : Summary) (condition : Bool) : Summary :=
  { read with reads := read.reads || condition,
              scoresDraw := read.scoresDraw || (condition && read.scores) }

def repeated (initial step : Summary) (count : Option Nat) : Summary :=
  { enumerable := initial.enumerable && step.enumerable, draws := initial.draws || step.draws,
    scores := initial.scores || step.scores, reads := initial.reads || step.reads,
    scoresDraw := initial.scoresDraw || step.scoresDraw,
    rows := do return (← initial.rows) * (← step.rows) ^ (← count) }

end Summary

def keyCount : {index : Ty} → Ch.Surface.Derived.Memo.FiniteKey index → Nat
  | _, .unit => 1
  | _, .bool => 2
  | _, .index shape => shape.foldr (· * ·) 1
  | _, .product left right => keyCount left * keyCount right
  | _, .sum left right => keyCount left + keyCount right

abbrev leaves : Partition context ty → Nat := Partition.leaves

def valueRows (value : Val (.real .unitInterval :: context) ty) : Nat :=
  (Partition.uniformValue listCarrier value).rows

def uniformRows? {grade : Grade} (body : Code (.real .unitInterval :: context) grade ty) :
    Option Nat := do
  let site ← Partition.uniformBody? listCarrier body
  guard site.result.isOk
  return site.rows

def uniformRows {grade : Grade} (body : Code (.real .unitInterval :: context) grade ty) : Nat :=
  (uniformRows? body).getD 2

def uniformSummary {grade : Grade} (body : Code (.real .unitInterval :: context) grade ty) : Summary :=
  match uniformRows? body with
  | some rows => { Summary.value with draws := true, reads := true, rows := some rows }
  | none => .refused

def bindSummary {first : Ty} {left right : Grade} (source : Code context left first)
    (body : Code (first :: context) right ty) (sourceRead bodyRead : Summary) : Summary :=
  match source, body with
  | .prim .uniform .argsNil, rest => uniformSummary rest
  | _, _ => sourceRead.seq bodyRead

def summaryAlgebra {State : Ctx → Type}
    (reads : ∀ {context ty}, State context → Var context ty → Bool)
    (extend : ∀ {context bound}, Bool → State context → State (bound :: context)) :
    Phrase.Algebra (fun context _ _ => State context → Summary) where
  var boundVar drawn := { Summary.value with reads := reads drawn boundVar }
  unit _ := .value
  atomEq _ _ left right drawn := .reading [left drawn, right drawn]
  indexEq _ _ left right drawn := .reading [left drawn, right drawn]
  indexArith _ _ _ left right drawn := .reading [left drawn, right drawn]
  literal _ _ _ := .value
  pair _ _ left right drawn := .reading [left drawn, right drawn]
  projectFirst _ child drawn := child drawn
  projectSecond _ child drawn := child drawn
  inl _ child drawn := child drawn
  inr _ child drawn := child drawn
  valueSumCases _ _ _ scrutinee left right drawn :=
    let condition := (scrutinee drawn).reads
    .reading [left (extend condition drawn), right (extend condition drawn), scrutinee drawn]
  lam _ body drawn := body (extend false drawn)
  app _ _ function argument drawn := .reading [function drawn, argument drawn]
  ite _ _ _ condition left right drawn := .reading [condition drawn, left drawn, right drawn]
  nullary _ _ := .value
  unary _ _ child drawn := child drawn
  binary _ _ _ left right drawn := .reading [left drawn, right drawn]
  reduce _ _ _ child drawn := child drawn
  tabulate _ body drawn := body (extend false drawn)
  tensorIndex _ _ tensor index drawn := .reading [tensor drawn, index drawn]
  dotGeneral _ _ _ _ _ lhs rhs drawn := .reading [lhs drawn, rhs drawn]
  scatterAdd _ _ _ _ baseTensor indices updates drawn :=
    .reading [baseTensor drawn, indices drawn, updates drawn]
  roll _ child drawn := child drawn
  unroll _ _ child drawn := child drawn
  fold _ _ _ algebra tree drawn := .reading [algebra drawn, tree drawn]
  argsNil _ := .value
  argsCons _ _ first rest drawn := .reading [first drawn, rest drawn]
  thunk _ body drawn := .reading [body drawn]
  ret _ value drawn := value drawn
  prim _ _ _ _ := .refused
  lift _ body drawn := body drawn
  bind source body sourceRead bodyRead drawn :=
    let first := sourceRead drawn
    bindSummary source body first (bodyRead (extend first.reads drawn))
  score _ weight drawn :=
    { Summary.value with scores := true, scoresDraw := (weight drawn).reads }
  sumCases _ _ _ scrutinee left right drawn :=
    let condition := (scrutinee drawn).reads
    ((left (extend condition drawn)).choice (right (extend condition drawn))).guarded condition
  superpose countable _ body drawn :=
    match Superpose.infer countable with
    | some finite =>
        let read := body (extend true drawn)
        { read with draws := true, rows := read.rows.map (keyCount finite * ·) }
    | none => .refused
  mem _ _ _ _ := .refused
  memRec _ _ _ _ _ _ _ := .refused
  vmap _ _ _ _ _ := .refused
  force _ _ _ := .refused
  promote _ _ _ := .refused
  fail _ := { Summary.value with rows := some 0 }
  fix _ _ _ _ _ := .refused
  rankFix _ _ _ _ _ _ _ _ := .refused
  foldM _ _ spelled initial step rows drawn :=
    let first := initial drawn
    let list := (rows drawn).reads
    let once := step (extend list (extend first.reads drawn))
    let read :=
      if once.reads && !first.reads then step (extend list (extend true drawn)) else once
    first.repeated (read.guarded list) ((Walk.spelled? spelled).map fun spelled => spelled.1.length)
  normalizeTotal _ _ _ := .refused

def algebra : Phrase.Algebra (fun context _ _ => Drawn context → Summary) :=
  summaryAlgebra (fun drawn v => drawn v) Drawn.below

abbrev Drawn.Environment (context : Ctx) := Option (Drawn context)

def Drawn.Environment.read (draws : Environment context) (v : Var context ty) : Bool :=
  match draws with
  | none => false
  | some env => env v

def Drawn.Environment.extend {bound : Ty} (own : Bool) (draws : Environment context) :
    Environment (bound :: context) :=
  match draws with
  | none => if own then some (Drawn.below true (fun _ => false)) else none
  | some env => some (Drawn.below own env)

def summaryAt {judgment : Judgment} (phrase : Phrase context judgment)
    (drawn : Drawn.Environment context) : Summary :=
  Phrase.walk (summaryAlgebra Drawn.Environment.read Drawn.Environment.extend) phrase drawn

def summary {judgment : Judgment} (phrase : Phrase context judgment) : Summary :=
  summaryAt phrase none

def Summary.enumerableScore (read : Summary) : Bool :=
  read.enumerable && read.scoresDraw

def point? (ty : Ty) : Option (Discrete.Point ty) :=
  (Discrete.infer ty).bind Discrete.point?

def eligibleSummary (context : Ctx) (result : Ty) (read : Summary) : Bool :=
  (point? result).isSome && (FirstOrderDecision.firstOrder? result).isSome &&
    (FirstOrderContext.decide? context).isSome && read.enumerableScore

def blockWhen {judgment : Judgment} (program : Phrase context judgment) : Bool :=
  match judgment with
  | .code .sfin result => eligibleSummary context result (summary program)
  | _ => false

def blockEligible (bound : Nat) (program : Code context .sfin ty) : Bool :=
  let read := summary program
  eligibleSummary context ty read && read.rows.any (· ≤ bound)

def enumerableScoreAt {judgment : Judgment} (program : Phrase context judgment)
    (drawn : Drawn.Environment context) : Bool :=
  (summaryAt program drawn).enumerableScore

theorem enumerableScoreAt_bind {first : Ty} {left right : Grade} (source : Code context left first)
    (body : Code (first :: context) right ty)
    (hs : ∀ env, enumerableScoreAt source env = false)
    (hb : ∀ env, enumerableScoreAt body env = false) (env : Drawn.Environment context) :
    enumerableScoreAt (.bind source body) env = false := by
  let read := summaryAt source env
  let rest := summaryAt body (Drawn.Environment.extend read.reads env)
  change (bindSummary source body read rest).enumerableScore = false
  have h₁ : read.enumerableScore = false := hs _
  have h₂ : rest.enumerableScore = false := hb _
  have seq : (read.seq rest).enumerableScore = false := by
    simp only [Summary.seq, Summary.enumerableScore] at h₁ h₂ ⊢
    grind
  cases source with
  | prim op args =>
    cases op with
    | require => exact seq
    | uniform =>
      cases args
      change (uniformSummary body).enumerableScore = false
      dsimp only [uniformSummary]
      split <;> rfl
  | _ => exact seq

theorem blockEligible_of_no_enumerableScore {bound : Nat} (program : Code context .sfin ty)
    (h : ∀ env, enumerableScoreAt program env = false) : blockEligible bound program = false := by
  have no : (summary program).enumerableScore = false := h none
  simp [blockEligible, eligibleSummary, no]

variable {α : Type} {parameters : Probability.Measure.Space α} {environment : FirstOrderContext context}
  {encoding : Encoding parameters environment}

@[trust_claim] noncomputable def exactBlockSupplied
    {grade : Grade} {result : FirstOrder ty} {source : Code context grade ty}
    (certificate : Exact.RuntimeTable.Certificate environment result source encoding := by assumption) :
    Weighted.Answer.Encoded.WeightedSamplerAnswer parameters environment
      source encoding :=
  Exact.Blocks.RuntimeBlock.runtimeBlock certificate

@[trust_claim] noncomputable def exactBlockBoolean
    {source : Code context .sfin .bool}
    (emission : {code : Val context (Accum listCarrier .bool) //
      Emits listCarrier source code} := by
      exact RePPL.Inference.Exact.Enumerate.Walk.tableOf RePPL.Inference.Exact.Enumerate.ListOps.listCarrier _
        (accepted := by decide +kernel)) :
    Weighted.Answer.Encoded.WeightedSamplerAnswer parameters environment
      source encoding :=
  Exact.Blocks.TableBlock.tableBlock (Exact.Sampling.RuntimeBoolean.certificate listCarrier emission.property)

/-- Runtime-enumeration rule for `WeightedSampler source` (grade `Measure`):
emits weighted rows dynamically at runtime, prepares cumulative suffix totals
once, draws an outcome proportionally to row weights, and returns the total
mass as the weight (returning a pure fallback with weight zero on zero total).

Requires `FirstOrder ty`, an inhabited fallback `Discrete.Point ty`, and a
certified `Emits listCarrier source code` emission (all inferred automatically
via `first_order`, `Discrete.Point.infer`, and `Walk.tableOf` when supported).

Surface usage: selected automatically by `derive` for discrete `WeightedSampler`
blocks, or invoked explicitly with `apply_rule exactBlockWeighted`. -/
@[api rules, trust_claim] noncomputable def exactBlockWeighted
    {source : Code context .sfin ty}
    (result : FirstOrder ty := by first | assumption | first_order)
    (point : Discrete.Point ty := by
      exact (RePPL.Inference.Exact.Enumerate.Discrete.Point.infer _).get (by decide))
    (emission : {code : Val context (Accum listCarrier ty) //
      Emits listCarrier source code} := by
      exact RePPL.Inference.Exact.Enumerate.Walk.tableOf RePPL.Inference.Exact.Enumerate.ListOps.listCarrier _
        (accepted := by decide +kernel)) :
    Weighted.Answer.Encoded.WeightedSamplerAnswer parameters environment
      source encoding :=
  Exact.Blocks.RuntimeBlock.runtimeBlock (emission.property.runtimeCertificate result point)

open Lean Meta


end RePPL.Inference.Weighted.ExactBlock.Rewrite

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
