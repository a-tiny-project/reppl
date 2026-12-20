module

public import RePPL.Ch.Surface.Derived.Memo.Literal
public import RePPL.Inference.Exact.Scalar.Finite
public meta import RePPL.Meta.Kernel.Result
public meta import Lean.Util.Recognizers
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Meta.Instances
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Instances
import all Lean.Parser.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Parser.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Ch.Meaning.Space.Types
open Ch.Surface.Derived.Memo
open Probability Probability.QuasiBorel Probability.Real Probability.Discrete
open Law.Continuous.Law (Scalar IntegralAnswer)

variable {Γ : Ctx}

namespace Law.Continuous.Law.Scalar

abbrev Emitter (Γ : Ctx) := Inputs Γ → List NNRat → Option (Scalar Γ)

open Ch.Syntax.Binding in
def project (value : Val Γ (.real .nonneg)) : Val Γ (.real .nonneg) :=
  let algebra : Phrase.Algebra (fun source judgment _ =>
      {target : Ctx} → Substitution source target → Phrase target judgment) :=
    { Phrase.substAlgebra with
      projectFirst := fun {_} {_} {_} _ child {_} substitution =>
        match child substitution with
        | .pair x _ => x
        | other => .projectFirst other
      projectSecond := fun {_} {_} {_} _ child {_} substitution =>
        match child substitution with
        | .pair _ y => y
        | other => .projectSecond other }
  Phrase.walk algebra value Substitution.id

def lookup : Emitter Γ := fun keys entries => do
  guard (entries.length == FiniteKey.Literal.size keys)
  let cells := entries.toArray
  let table := FiniteKey.Literal.table (Γ := Γ) keys (.real .nonneg) fun i =>
    let cell := cells[i]?.getD 0
    ⟨cell.val, decide_eq_true cell.nonnegative⟩
  let value := project <| keys.read (result := .real .nonneg) table (arguments Γ)
  if valid : Ch.Syntax.Core.Pure value then return ⟨value, valid⟩ else none

def digits (values : List NNRat) : List (Nat × Nat) :=
  values.map fun q => (q.val.num.toNat, q.val.den)

def fractions (values : List (Nat × Nat)) : List NNRat :=
  values.map fun q => .ofRat (Rat.divInt q.1 q.2)
    (Rat.divInt_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))

structure Checked (source : Scalar Γ) (emit : Emitter Γ) where
  layout : {keys // inputs? Γ = some keys}
  data : {cells // source.entries? layout.val = some cells}
  ready : {s // emit layout.val data.val = some s}
  correct : ready.val.entries? layout.val = some data.val

def uncheckedEntries? (keys : Inputs Γ) (s : Scalar Γ) : Option (List NNRat) :=
  (keys.keys Ch.Exact.Core.base).mapM fun x =>
    Ch.Exact.Term.NNTerm.rational? (s.value.eval Ch.Exact.Core.base s.executable (unpack Γ x))

open Lean Elab Tactic Meta in
meta def normalizedWeights (data : Expr) : MetaM Expr := do
  let raw ← RePPL.Meta.Kernel.kernelNormal (mkApp (Lean.mkConst ``digits) data)
  return mkApp (Lean.mkConst ``fractions) raw

open Lean Elab Tactic Meta in
meta def materialize (failure : String)
    (normalize : Expr → MetaM Expr := RePPL.Meta.Kernel.kernelNormal) : TacticM Unit :=
  RePPL.Meta.Kernel.fillEquation fun computation statement => do
    let proposal := if computation.isAppOf ``entries? then
      mkAppN (Lean.mkConst ``uncheckedEntries?) computation.getAppArgs
    else computation
    let some result ← RePPL.Meta.Kernel.kernelWhnf? proposal
      | throwError "the computation still depends on an open parameter"
    let (``Option.some, #[_, data]) := result.getAppFnArgs | throwError "{failure}"
    let value ← normalize data
    let proof ← try
        RePPL.Meta.Kernel.kernelEquation (statement value)
      catch ex =>
        if ex.isInterrupt || proposal == computation then throw ex
        let some result ← RePPL.Meta.Kernel.kernelWhnf? computation | throw ex
        unless result.isAppOf ``Option.none do throw ex
        throwError "precompute could not certify a comparison in the original scalar"
    return (value, proof)

open Lean Elab Tactic Meta in
meta def values? (expression : Expr) : MetaM (Option (List Rat)) := do
  let some result ← RePPL.Meta.Kernel.kernelWhnf? expression | return none
  let (``Option.some, #[_, data]) := result.getAppFnArgs | return none
  let raw ← RePPL.Meta.Kernel.kernelNormal (mkApp (Lean.mkConst ``digits) data)
  let some (_, cells) := raw.listLit? | return none
  return cells.mapM fun cell => do
    let (``Prod.mk, #[_, _, numerator, denominator]) := cell.getAppFnArgs | none
    let n ← numerator.rawNatLit? <|> numerator.nat?
    let d ← denominator.rawNatLit? <|> denominator.nat?
    return mkRat n d

open Lean Elab Tactic Meta in
meta def verify : TacticM Unit := do
  liftMetaTactic fun goal => goal.withContext do
    if ← RePPL.Meta.Kernel.sameByKernel? goal then return []
    let some (_, actual, expected) := (← instantiateMVars (← goal.getType)).eq?
      | throwError "expected a table equation"
    if let some wanted ← values? expected then
      if let some found ← values? actual then
        for a in found, b in wanted, i in [:wanted.length] do
          if a != b then
            throwError "precompute expected {b} at entry {i+1}, but the replacement gives {a}"
    throwError "precompute could not verify the replacement at every input"

end Law.Continuous.Law.Scalar

variable {X : Core.Law.QSpace} {g : Grade} {B : Ty} {f : (space B).Carrier → ENNReal}
  {encode : Hom X (environment Γ)} {model : Code Γ g B}

@[macro_inline, trust_claim] def replaceScalar
    (answer : IntegralAnswer encode model f) (scalar : Scalar Γ)
    (same : answer.exhibit.eval = scalar.eval) : IntegralAnswer encode model f where
  exhibit := scalar
  holds := by
    refine ⟨answer.target, answer.witness, answer.denotation, answer.satisfaction, ?_⟩
    intro x
    change ENNReal.finite (scalar.eval (encode x)) = _
    rw [← same]
    exact answer.realization x

open Law.Continuous.Law.Scalar

/-- Evaluate an integral or mass once per finite input during elaboration.
`precompute answer` returns the same request with literal code for a closed
input and a lookup for finite inputs. Every entry must be a rational number
that the exact evaluator can determine.

An optional `emit` function receives the finite keys and values in key order.
It can supply any pure scalar. Lean checks its result against every original
entry before accepting the new answer. -/
@[api extending, macro_inline, trust_claim] def precompute (answer : IntegralAnswer encode model f)
    (emit : Emitter Γ := lookup)
    (table : Checked answer.exhibit emit := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · run_tac
        RePPL.Inference.Exact.Law.Continuous.Law.Scalar.materialize
          "precompute needs finite inputs"
      · run_tac
        RePPL.Inference.Exact.Law.Continuous.Law.Scalar.materialize
          "precompute needs a rational value at every input"
          RePPL.Inference.Exact.Law.Continuous.Law.Scalar.normalizedWeights
      · run_tac
        RePPL.Inference.Exact.Law.Continuous.Law.Scalar.materialize
          "the chosen representation could not store these values"
      · run_tac RePPL.Inference.Exact.Law.Continuous.Law.Scalar.verify) :
    IntegralAnswer encode model f :=
  replaceScalar answer table.ready.val (agree table.layout.val table.data.property table.correct)

end RePPL.Inference.Exact

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
