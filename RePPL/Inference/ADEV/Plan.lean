module

public meta import RePPL.Ch.Syntax.Type.WalkSimp
public import RePPL.Ch.Syntax.Type.WalkSimp
public import RePPL.Inference.ADEV.Rules
public import RePPL.Inference.ADEV.Built
public import RePPL.Inference.ADEV.Rules.Score
public import RePPL.Inference.ADEV.Rules.Phantom
public import RePPL.Inference.ADEV.Rules.Normalize
public import RePPL.Inference.ADEV.Rules.Constructs
public import RePPL.Inference.ADEV.Plan.At
public meta import RePPL.Inference.ADEV.Plan.At
public import RePPL.Ch.Syntax.Notation
meta import Trust.Claim

@[expose] public section

/-! The plan of the continuous ADEV fold.

`adevBuild` is one structural recursion over a Church computation. At each
node it applies the rule its head constructor names, against the loss handed
down from the node's continuation, and it exposes what the rule still needs as
an ordinary Lean type. What it builds is `Built`: the source interpretation,
the generated program, and the proof that the program is sound for the source.

Every node is offered as a cut. Its premise is either the whole `Built` for
that node or the rule's own premises. A registered summary at a named function
fills the first, so the fold never recurses into the body of a function whose
soundness is proved once in a library. The `gaussian` sampler's accept loop
compares draws, and its summary is how the fold passes it.

A loss moves top down. The root's loss is the caller's, a branch's loss is the
parent's read beneath the branch's binder, and a bind hands its source
`Loss.bind` of its continuation. So a bind builds its continuation first.

A bind whose continuation compares a bound value with a value that moves with
the parameters is refused. The bound value is where a random result enters,
and a pathwise derivative of a threshold on it is zero even where the
threshold's expectation moves. A value moves when its type mentions a real:
the relation holds a draw, a Boolean or an index constant along every related
curve, so a comparison of draws with constants alone is steady. The premise
there is `MissingRule comparisonRule`, which has no inhabitant, and its type
names the distribution-aware rule the site needs. A comparison of the
parameters alone is read exactly wherever it is admissible, so a value site
asks only that: distinct operands, or a comparison constant along every
related curve.

A uniform draw bound into a comparison of the draw with a boundary, whose
boundary and branches do not read the draw, takes the phantom rule ahead of
the comparison refusal and the ordinary bind: its law moves with the boundary
while each draw's result is steady.

A categorical call takes its registered score summary before expansion. The
summary keeps the weights' value and dual evidence, the total's dual evidence,
and the support premise along the loss's domain.

Where the source build plan leaves a node open, so does this plan: a bind or a
case split over a type that is not first order, an infinite or empty
superposition, a non-thunk force, a non-empty or runtime fold, a memo table, a
map, or recursion. Their premise is the whole `Built`.
-/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Plan

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Walk.Step RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Carrier.Space RePPL.Ch.Syntax.FirstOrderDecision
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {side : Side}

/-! ### Refusals -/

/-- A site the fold has no rule for, named by the rule it would need. It has no
constructor, so a plan whose premise mentions it cannot be completed. -/
inductive MissingRule (rule : String) : Type

/-- The rule a comparison of a bound value with a moving value needs. -/
def comparisonRule : String := "distribution-aware comparison"

/-- Refuse a site and name the missing rule. -/
def missing {Result : Type} (rule : String) : Refinement.{1, 1} Result where
  Premise := MissingRule rule
  reconstruct := fun absent => nomatch absent

mutual
/-- Whether a value of a type can move along a related curve: whether the type
mentions a real, a nonnegative real or a positive real anywhere. The relation
holds every other type's curves constant near zero. The flag decides only
whether the fold refuses a comparison by name. It does not decide soundness: a
comparison the scan passes keeps its admissibility premise, which Lean still
checks. -/
def Ty.moves : Ty → Bool
  | .real domain => domain.dualPrimal.isSome
  | .unit | .bool | .atom | .nat | .index _ => false
  | .product left right | .sum left right | .arrow left right => Ty.moves left || Ty.moves right
  | .tensor _ element | .thunk _ element => Ty.moves element
  | .data _ fields _ => Fields.moves fields
/-- Whether some field of a declaration moves. -/
def Fields.moves : {children : Children} → Fields children → Bool
  | _, .nil => false
  | _, .cons head tail => FieldList.moves head || Fields.moves tail
/-- Whether some field of a sort moves. -/
def FieldList.moves : {ctors : List (List Nat)} → FieldList ctors → Bool
  | _, .nil => false
  | _, .cons field tail => Ty.moves field || FieldList.moves tail
end

/-- Whether a variable moves along a related curve, read from its type. -/
def varMoves {context : Ctx} {ty : Ty} (_ : Var context ty) : Bool := Ty.moves ty

/-- Whether a variable is one of the `bound` innermost binders of its context. -/
def withinBinders : {context : Ctx} → {ty : Ty} → Var context ty → Nat → Bool
  | _, _, .head, bound => 0 < bound
  | _, _, .tail rest, bound + 1 => withinBinders rest bound
  | _, _, .tail _, 0 => false

/-- How many binders sit between a variable and its context's head. -/
def binderDepth : {context : Ctx} → {ty : Ty} → Var context ty → Nat
  | _, _, .head => 0
  | _, _, .tail rest => binderDepth rest + 1

/-- What `comparisonScan` reports about a phrase: whether it mentions a bound
variable, whether it mentions a variable that moves, and whether it compares a
bound value with a moving one. -/
structure ComparisonScan where
  mentionsBound : Bool
  mentionsMoving : Bool
  comparesBound : Bool

namespace ComparisonScan

/-- A leaf that mentions no variable. -/
def closed : ComparisonScan := ⟨false, false, false⟩

/-- Two children side by side. -/
def join (left right : ComparisonScan) : ComparisonScan :=
  ⟨left.mentionsBound || right.mentionsBound, left.mentionsMoving || right.mentionsMoving,
    left.comparesBound || right.comparesBound⟩

/-- A comparison of two children. -/
def compare (left right : ComparisonScan) : ComparisonScan :=
  let both := join left right
  ⟨both.mentionsBound, both.mentionsMoving,
    both.comparesBound || (both.mentionsBound && both.mentionsMoving)⟩

end ComparisonScan

open RePPL.Inference.ADEV.Plan.ComparisonScan in
/-- The scan of a binary row from its operands' scans: a comparison compares
them, and every other row joins them. -/
def BinaryOp.comparisonScan :
    {left right result : Ty} →
      BinaryOp left right result →
      ComparisonScan →
      ComparisonScan →
      ComparisonScan
  | _, _, _, .add _ => join
  | _, _, _, .mul _ => join
  | _, _, _, .sub => join
  | _, _, _, .div _ => join
  | _, _, _, .lt _ => compare
  | _, _, _, .natEq => join
  | _, _, _, .natAdd => join
  | _, _, _, .natSub => join
  | _, _, _, .natMul => join
  | _, _, _, .natDiv => join
  | _, _, _, .natMod => join
  | _, _, _, .natLt => join

/-- Only C1's checked call view can hide a decoder from the comparison scan. -/
def categoricalThresholdCut {context : Ctx} : {judgment : Judgment} → Phrase context judgment → Bool
  | .code .prob (.index [count]), program =>
      if nonzero : count ≠ 0 then
        letI : NeZero count := ⟨nonzero⟩; (RePPL.Distributions.Categorical.Code.view? program).isSome
      else false
  | _, _ => false
example :
    categoricalThresholdCut (ch% index ⊢ pure index : Code [.index [0]] .prob (.index [0])) =
      false :=
  rfl
example :
    categoricalThresholdCut ((RePPL.Distributions.Categorical.Code.code 2 (ch% weights ⊢ weights) :
        Code [.tensor [2] (.real .nonneg)] .prob (.index [2])).lift) = false :=
  rfl

open RePPL.Inference.ADEV.Plan.ComparisonScan in
/-- Scan a phrase for a comparison whose operands mention one of the `bound`
innermost variables and a variable that moves. Each binder the scan passes adds
one. -/
@[trust_claim] def comparisonScan :
    {context : Ctx} →
      {judgment : Judgment} →
      (bound : Nat) →
      Phrase context judgment →
      ComparisonScan
  | _, _, bound, .var index => ⟨withinBinders index bound, varMoves index, false⟩
  | _, _, _, .unit => closed
  | _, _, bound, .atomEq left right => join (comparisonScan bound left) (comparisonScan bound right)
  | _, _, bound, .indexEq left right =>
      join (comparisonScan bound left) (comparisonScan bound right)
  | _, _, bound, .indexArith _ left right =>
      join (comparisonScan bound left) (comparisonScan bound right)
  | _, _, _, .nullary _ => closed
  | _, _, _, .literal _ _ => closed
  | _, _, bound, .pair left right => join (comparisonScan bound left) (comparisonScan bound right)
  | _, _, bound, .projectFirst child => comparisonScan bound child
  | _, _, bound, .projectSecond child => comparisonScan bound child
  | _, _, bound, .inl child => comparisonScan bound child
  | _, _, bound, .inr child => comparisonScan bound child
  | _, _, bound, .valueSumCases scrutinee left right =>
      join (comparisonScan bound scrutinee)
        (join (comparisonScan (bound + 1) left) (comparisonScan (bound + 1) right))
  | _, _, bound, .lam body => comparisonScan (bound + 1) body
  | _, _, bound, .app function argument =>
      join (comparisonScan bound function) (comparisonScan bound argument)
  | _, _, bound, .ite condition left right =>
      join (comparisonScan bound condition)
        (join (comparisonScan bound left) (comparisonScan bound right))
  | _, _, bound, .unary _ child => comparisonScan bound child
  | _, _, bound, .binary op left right =>
      BinaryOp.comparisonScan op (comparisonScan bound left) (comparisonScan bound right)
  | _, _, bound, .reduce _ _ tensor => comparisonScan bound tensor
  | _, _, bound, .tabulate body => comparisonScan (bound + 1) body
  | _, _, bound, .tensorIndex tensor index =>
      join (comparisonScan bound tensor) (comparisonScan bound index)
  | _, _, bound, .dotGeneral _ _ _ lhs rhs =>
      join (comparisonScan bound lhs) (comparisonScan bound rhs)
  | _, _, bound, .scatterAdd _ baseTensor indices updates =>
      join (comparisonScan bound baseTensor)
        (join (comparisonScan bound indices) (comparisonScan bound updates))
  | _, _, bound, .roll child => comparisonScan bound child
  | _, _, bound, .unroll child _ => comparisonScan bound child
  | _, _, bound, .fold algebra tree _ =>
      join (comparisonScan bound algebra) (comparisonScan bound tree)
  | _, _, _, .argsNil => closed
  | _, _, bound, .argsCons first rest =>
      join (comparisonScan bound first) (comparisonScan bound rest)
  | _, _, bound, .ret value => comparisonScan bound value
  | _, _, bound, .prim _ arguments => comparisonScan bound arguments
  | _, _, bound, .lift body => comparisonScan bound body
  | _, _, bound, .bind source body =>
      if categoricalThresholdCut (.bind source body) then comparisonScan bound source
      else join (comparisonScan bound source) (comparisonScan (bound + 1) body)
  | _, _, bound, .score weight => comparisonScan bound weight
  | _, _, bound, .sumCases scrutinee left right =>
      join (comparisonScan bound scrutinee)
        (join (comparisonScan (bound + 1) left) (comparisonScan (bound + 1) right))
  | _, _, bound, .superpose _ body => comparisonScan (bound + 1) body
  | _, _, bound, .mem _ body => comparisonScan (bound + 1) body
  | _, _, bound, .memRec _ _ _ body => comparisonScan (bound + 2) body
  | _, _, bound, .vmap values body =>
      join (comparisonScan bound values) (comparisonScan (bound + 1) body)
  | _, _, bound, .thunk body => comparisonScan bound body
  | _, _, bound, .force value => comparisonScan bound value
  | _, _, bound, .promote body => comparisonScan bound body
  | _, _, _, .fail => closed
  | _, _, bound, .fix initial body =>
      join (comparisonScan bound initial) (comparisonScan (bound + 2) body)
  | _, _, bound, .rankFix _ _ initial body =>
      join (comparisonScan bound initial) (comparisonScan (bound + 2) body)
  | _, _, bound, .foldM initial step rows =>
      join (comparisonScan bound initial)
        (join (comparisonScan (bound + 2) step) (comparisonScan bound rows))
  | _, _, bound, .normalizeTotal body => comparisonScan bound body
termination_by structural _ _ _ phrase => phrase

/-- A least position, or none. -/
def lesser : Option Nat → Option Nat → Option Nat
  | some left, some right => some (min left right)
  | some left, none => some left
  | none, right => right

/-- Whether a least position lies within `bound` binders. -/
def below : Option Nat → Nat → Bool
  | some position, bound => decide (position < bound)
  | none, _ => false

/-- What `comparisonScan` reports about a phrase at every bound at once: the
least position of a variable it mentions, whether it mentions a variable that
moves, and the least position of a variable read by one of its comparisons
with a moving value. A position counts the binders between the phrase and the
variable's binder. Since it names no bound, a phrase's summary is the same
wherever the phrase occurs, so a bind's continuation and every continuation
beneath it share theirs. -/
structure ComparisonSummary where
  least : Option Nat
  moving : Bool
  compared : Option Nat

namespace ComparisonSummary

/-- A leaf that mentions no variable. -/
def closed : ComparisonSummary := ⟨none, false, none⟩

/-- Two children side by side. -/
def join (left right : ComparisonSummary) : ComparisonSummary :=
  ⟨lesser left.least right.least, left.moving || right.moving, lesser left.compared right.compared⟩

/-- A comparison of two children. -/
def compare (left right : ComparisonSummary) : ComparisonSummary :=
  let both := join left right
  ⟨both.least, both.moving, lesser both.compared (if both.moving then both.least else none)⟩

/-- A child read beneath one binder, which is position zero inside it. -/
def shift (child : ComparisonSummary) : ComparisonSummary :=
  ⟨child.least.map Nat.pred, child.moving, child.compared.map Nat.pred⟩

/-- The scan at `bound` binders. -/
def scan (summary : ComparisonSummary) (bound : Nat) : ComparisonScan :=
  ⟨below summary.least bound, summary.moving, below summary.compared bound⟩

end ComparisonSummary

open RePPL.Inference.ADEV.Plan.ComparisonSummary in
/-- A binary row's summary from its operands' summaries, by the rows of
`BinaryOp.comparisonScan`. -/
def BinaryOp.comparisonSummary :
    {left right result : Ty} →
      BinaryOp left right result →
      ComparisonSummary →
      ComparisonSummary →
      ComparisonSummary
  | _, _, _, .add _ => join
  | _, _, _, .mul _ => join
  | _, _, _, .sub => join
  | _, _, _, .div _ => join
  | _, _, _, .lt _ => compare
  | _, _, _, .natEq => join
  | _, _, _, .natAdd => join
  | _, _, _, .natSub => join
  | _, _, _, .natMul => join
  | _, _, _, .natDiv => join
  | _, _, _, .natMod => join
  | _, _, _, .natLt => join

open RePPL.Inference.ADEV.Plan.ComparisonSummary in
/-- `comparisonScan`'s clauses at no particular bound: each binder the scan
would pass shifts the child's positions down by one. -/
def comparisonSummary :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → ComparisonSummary
  | _, _, .var index => ⟨some (binderDepth index), varMoves index, none⟩
  | _, _, .unit => closed
  | _, _, .atomEq left right => join (comparisonSummary left) (comparisonSummary right)
  | _, _, .indexEq left right => join (comparisonSummary left) (comparisonSummary right)
  | _, _, .indexArith _ left right => join (comparisonSummary left) (comparisonSummary right)
  | _, _, .nullary _ => closed
  | _, _, .literal _ _ => closed
  | _, _, .pair left right => join (comparisonSummary left) (comparisonSummary right)
  | _, _, .projectFirst child => comparisonSummary child
  | _, _, .projectSecond child => comparisonSummary child
  | _, _, .inl child => comparisonSummary child
  | _, _, .inr child => comparisonSummary child
  | _, _, .valueSumCases scrutinee left right =>
      join (comparisonSummary scrutinee)
        (join (shift (comparisonSummary left)) (shift (comparisonSummary right)))
  | _, _, .lam body => shift (comparisonSummary body)
  | _, _, .app function argument => join (comparisonSummary function) (comparisonSummary argument)
  | _, _, .ite condition left right =>
      join (comparisonSummary condition) (join (comparisonSummary left) (comparisonSummary right))
  | _, _, .unary _ child => comparisonSummary child
  | _, _, .binary op left right =>
      BinaryOp.comparisonSummary op (comparisonSummary left) (comparisonSummary right)
  | _, _, .reduce _ _ tensor => comparisonSummary tensor
  | _, _, .tabulate body => shift (comparisonSummary body)
  | _, _, .tensorIndex tensor index => join (comparisonSummary tensor) (comparisonSummary index)
  | _, _, .dotGeneral _ _ _ lhs rhs => join (comparisonSummary lhs) (comparisonSummary rhs)
  | _, _, .scatterAdd _ baseTensor indices updates =>
      join (comparisonSummary baseTensor)
        (join (comparisonSummary indices) (comparisonSummary updates))
  | _, _, .roll child => comparisonSummary child
  | _, _, .unroll child _ => comparisonSummary child
  | _, _, .fold algebra tree _ => join (comparisonSummary algebra) (comparisonSummary tree)
  | _, _, .argsNil => closed
  | _, _, .argsCons first rest => join (comparisonSummary first) (comparisonSummary rest)
  | _, _, .ret value => comparisonSummary value
  | _, _, .prim _ arguments => comparisonSummary arguments
  | _, _, .lift body => comparisonSummary body
  | _, _, .bind source body =>
      if categoricalThresholdCut (.bind source body) then comparisonSummary source
      else join (comparisonSummary source) (shift (comparisonSummary body))
  | _, _, .score weight => comparisonSummary weight
  | _, _, .sumCases scrutinee left right =>
      join (comparisonSummary scrutinee)
        (join (shift (comparisonSummary left)) (shift (comparisonSummary right)))
  | _, _, .superpose _ body => shift (comparisonSummary body)
  | _, _, .mem _ body => shift (comparisonSummary body)
  | _, _, .memRec _ _ _ body => shift (shift (comparisonSummary body))
  | _, _, .vmap values body => join (comparisonSummary values) (shift (comparisonSummary body))
  | _, _, .thunk body => comparisonSummary body
  | _, _, .force value => comparisonSummary value
  | _, _, .promote body => comparisonSummary body
  | _, _, .fail => closed
  | _, _, .fix initial body =>
      join (comparisonSummary initial) (shift (shift (comparisonSummary body)))
  | _, _, .rankFix _ _ initial body =>
      join (comparisonSummary initial) (shift (shift (comparisonSummary body)))
  | _, _, .foldM initial step rows =>
      join (comparisonSummary initial)
        (join (shift (shift (comparisonSummary step))) (comparisonSummary rows))
  | _, _, .normalizeTotal body => comparisonSummary body
termination_by structural _ _ phrase => phrase

open RePPL.Inference.ADEV.Plan.ComparisonSummary in
/-- Refuse a bind whose continuation compares the bound value, or a variable
bound beneath it, with a value that moves, and otherwise plan it. -/
def refuseComparison {context : Ctx} {first : Ty} {judgment : Judgment} {Result : Type}
    (continuation : Phrase (first :: context) judgment) (plan : Refinement.{1, 1} Result) :
    Refinement.{1, 1} Result :=
  if ((comparisonSummary continuation).scan 1).comparesBound then missing comparisonRule else plan

/-- The most entries one generated program may deliver. A point delivers one,
so the limit leaves every program of points unchanged. -/
def maxWidth : Nat := 64

/-- A node whose generated program would deliver more entries than the limit,
named by the node and the count it would deliver. It has no constructor, so a
plan whose premise mentions it cannot be completed. -/
inductive WidthBeyond {context : Ctx} {grade : Grade} {ty : Ty} (node : Code context grade ty)
    (count limit : Nat) : Type

/-- Continue a node's plan when the count it would deliver is within the
limit, and refuse it otherwise. A rule that delivers several entries reads the
count from its code and asks this before it builds the node's program. The
fold's own rules deliver points. -/
def within {context : Ctx} {grade : Grade} {ty : Ty} {Result : Type} (node : Code context grade ty)
    (count limit : Nat) (plan : Refinement.{1, 1} Result) : Refinement.{1, 1} Result :=
  if count ≤ limit then plan
  else { Premise := WidthBeyond node count limit, reconstruct := fun absent => nomatch absent }

/-! ### Value sites -/

/-- Offer the whole result as the premise's alternative, at the fold's
universes. A registered summary supplies that alternative. -/
def cut {Result : Type} (plan : Refinement.{1, 1} Result) : Refinement.{1, 1} Result := plan.withCut

/-- Refine a result, then a second whose type depends on the first, at the
fold's universes. -/
def andThen {Result : Type} {Next : Result → Type} (first : Refinement.{1, 1} Result)
    (next : (result : Result) → Refinement.{1, 1} (Next result)) :
    Refinement.{1, 1} ((result : Result) ×' Next result) :=
  Refinement.andThen first next

/-- Take one datum as the premise, then the rest of the plan it determines, at
the fold's universes. -/
def given {Head Result : Type} (rest : Head → Refinement.{1, 1} Result) :
    Refinement.{1, 1} Result :=
  Refinement.dependent Head rest

/-- Plan a value's purity, then the rest of the site. Purity is all a site asks
of a value: its dual's purity follows, and so does the measurability of both. -/
noncomputable def valueSite {context : Ctx} {ty : Ty} {Result : Type} (value : context ⊢ ty)
    (rest : Pure value → Refinement.{1, 1} Result) : Refinement.{1, 1} Result :=
  (andThen (Refinement.identity (PLift (Pure value))) fun pure => rest pure.down).map
    fun built => built.2

/-- Leave one proposition as the premise and finish with its proof. -/
def assume {Result : Type} (claim : Prop) (finish : claim → Result) : Refinement.{1, 1} Result where
  Premise := PLift claim
  reconstruct := fun proof => finish proof.down

/-- Leave a property along related curves in the loss's domain as the premise.
The loss is matched first, so a plan built at a concrete loss states the
domain that loss carries, not a projection of it. -/
def assumeAlong {context : Ctx} {ty : Ty} {result : FirstOrder ty} {Result : Type}
    (data : Rules.LossData context result)
    (property : (selection.Carrier → Env base context) →
      Env base (Dual.Core.dualCtx context) →
      Prop)
    (finish : Rules.AlongRelated (side := side) context data.domain property → Result) :
    Refinement.{1, 1} Result :=
  match data, finish with
  | { domain, .. }, finish =>
      assume (Rules.AlongRelated (side := side) context domain property) finish

/-- Leave normalize's mass obligation on the loss's domain as the premise. The
loss is matched first, as `assumeAlong` matches it. -/
def massObligation {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {code : Code context grade ty} {Result : Type} (loss : Rules.Loss context result side)
    (interpretation : FirstOrderInterpretation environment result code)
    (finish : Rules.Normalize.NormalizeMass interpretation loss.domain side → Result) :
    Refinement.{1, 1} Result :=
  match loss, finish with
  | { domain, .. }, finish =>
      (Refinement.identity (Rules.Normalize.NormalizeMass interpretation domain side)).map finish

section Shared

variable {context : Ctx}

@[trust_claim] structure GradientNode {grade : Grade} {ty : Ty} (environment : FirstOrderContext context)
    (result : FirstOrder ty) (program : Code context grade ty) : Type where
  interpretation : FirstOrderInterpretation environment result program
  generated : Code.Generated environment result

/-- A gradient certificate is sound at loss data when the generated program is
sound for the source against the data under every proof that the data is
related. The plan hands down data, and relatedness is proved by the soundness
induction. -/
@[trust_claim] def GradientNode.Sound {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {program : Code context grade ty} (data : Rules.LossData context result)
    (node : GradientNode environment result program)
    (side : Probability.Analysis.Real.Side := .two) : Prop :=
  ∀ related : data.Related side, Rules.Sound node.interpretation node.generated ⟨data, related⟩

/-- The site of a return: admissibility against the data's domain. -/
@[trust_claim] noncomputable def gradientRetSite {ty : Ty} (value : context ⊢ ty)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (data : Rules.LossData context result) (pure : Pure value) :
    Refinement.{1, 1}
      {node : GradientNode environment result (.ret value) // node.Sound (side := side) data} :=
  assumeAlong data
    (fun curve _ => Dual.Admissibility.Admissible side value pure (curve zero))
    fun admissible =>
      ⟨⟨FirstOrderInterpretation.ret (value := value) pure, Code.Generated.ret value pure⟩,
        fun related => Rules.Sound.ret value pure ⟨data, related⟩ admissible⟩

/-- The site of a score: admissibility against the data's domain. -/
@[trust_claim] noncomputable def gradientScoreSite (weight : context ⊢ ℝ≥0)
    (environment : FirstOrderContext context) (result : FirstOrder (ty% Unit))
    (data : Rules.LossData context result) (pure : Pure weight) :
    Refinement.{1, 1}
      {node : GradientNode environment result (.score weight) // node.Sound (side := side) data} :=
  assumeAlong data
    (fun curve _ => Dual.Admissibility.Admissible side weight pure (curve zero))
    fun admissible =>
      ⟨⟨FirstOrderInterpretation.score (weight := weight) pure,
          Code.Generated.score (environment := environment) weight pure⟩,
        fun related => Rules.Sound.score weight pure ⟨data, related⟩ admissible⟩

/-- A certificate sound at a loss's data is a built node at that loss: the loss
carries the proof that its data is related. -/
def Built.ofNode {grade : Grade} {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {program : Code context grade ty}
    {loss : Rules.Loss context result side}
    (node : {node : GradientNode environment result program //
      node.Sound (side := side) loss.toLossData}) : Built environment result program loss :=
  ⟨node.1.interpretation, node.1.generated, node.2 loss.related⟩

end Shared

/-! ### The fold -/

/-- What one step of the fold delivers at each judgment. A computation delivers
its plan against every loss, and a value or an argument tuple nothing: a value
is planned at the site that uses it. -/
def AdevMotive {context : Ctx} : {judgment : Judgment} → Phrase context judgment → Type 1
  | .code _ ty, program =>
      (environment : FirstOrderContext context) →
        (result : FirstOrder ty) →
        ∀ {side : Side},
          (loss : Rules.Loss context result side) →
            Refinement.{1, 1} (Built environment result program loss)
  | .val _, _ => PUnit.{2}
  | .args _, _ => PUnit.{2}

/-! ### The phantom site -/

/-- The phantom plan at its recognized site: asks `PhantomAdmissible` along the
loss's domain and delegates reconstruction to `phantomDeriv`. -/
noncomputable def phantomPlan {context : Ctx} {ty : Ty} {value : (context, 𝕀) ⊢ ty}
    (site : Rules.Phantom.PhantomSite value) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (loss : Rules.Loss context result side)
    (boundaryPure : Pure site.boundary) (thenPure : Pure site.thenValue)
    (elsePure : Pure site.elseValue) :
    Refinement.{1, 1}
      (Built environment result (.bind (.prim .uniform .argsNil) (.ret value)) loss) :=
  assumeAlong loss.toLossData
    (fun curve _ =>
      Rules.Phantom.PhantomAdmissible (side := side) site environment result boundaryPure
        thenPure elsePure curve)
    (phantomDeriv site environment result loss boundaryPure thenPure elsePure)

/-- A uniform draw bound into a comparison of the draw with a boundary: the
value sites of the boundary and both branches, then the phantom plan. -/
noncomputable def phantomBuild {context : Ctx} {ty : Ty} {value : (context, 𝕀) ⊢ ty}
    (site : Rules.Phantom.PhantomSite value) :
    AdevMotive (Phrase.bind (.prim .uniform .argsNil) (.ret value) : Code context _ ty) :=
  fun environment result {_} loss =>
    cut <| valueSite site.boundary fun boundaryPure =>
      valueSite site.thenValue fun thenPure =>
        valueSite site.elseValue fun elsePure =>
          phantomPlan site environment result loss boundaryPure thenPure elsePure

/-- A child's plan carried up to an immediately enclosing eliminator: the
source of a `normalizeTotal` (read by promoted `normalizeOk`) or the body of a
`thunk` (read by `force`). Any other phrase carries nothing. -/
def AdevInner {context : Ctx} : {judgment : Judgment} → Phrase context judgment → Type 1
  | _, .normalizeTotal source => AdevMotive source
  | _, .thunk body => AdevMotive body
  | _, _ => PUnit.{2}

/-- What promoting a phrase plans, read where the phrase can be promoted. -/
def AdevPromoted {context : Ctx} : {judgment : Judgment} → Phrase context judgment → Type 1
  | .code .sfin _, body => AdevMotive (Phrase.promote body)
  | _, _ => PUnit.{2}

/-- A promoted body that is only a cut. -/
noncomputable def AdevPromoted.identity {context : Ctx} :
    {judgment : Judgment} → (phrase : Phrase context judgment) → AdevPromoted phrase
  | .code .sfin _, _ => fun _ _ {_} _ => Refinement.identity _
  | .code .prob _, _ => PUnit.unit
  | .val _, _ => PUnit.unit
  | .args _, _ => PUnit.unit

/-- One step of the fold: the phrase's plan, and what an arm above reads of it. An
arm reads this and never launches a walk from its raw child. -/
structure AdevStep {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    Type 1 where
  plan : AdevMotive phrase
  inner : AdevInner phrase
  promoted : AdevPromoted phrase

/-- A bind's promotion. A promoted `normalizeOk` applies the normalization rule to the
plan its normalizer carries up, and every other promoted bind is only a cut. -/
noncomputable def adevPromoteBind {context : Ctx} {first ty : Ty} {left right : Grade} :
    (source : Phrase context (.code left first)) →
      (body : Phrase (first :: context) (.code right ty)) →
      AdevInner source →
      AdevPromoted (Phrase.bind source body)
  | .normalizeTotal source, body, plan =>
      match Code.okTail? body with
      | none => AdevPromoted.identity _
      | some found => by
          have grade := found.down.grade
          have same := found.down.same
          have code := found.down.code
          cases grade
          cases same
          cases eq_of_heq code
          exact fun environment result {_} loss =>
            cut <| (andThen (plan environment result loss) fun built =>
                massObligation loss built.interpretation fun obligation =>
                  (⟨built.interpretation.promoteNormalizeOk obligation.weights.normalizable,
                    built.generated.normalize obligation.mass obligation.pure,
                    Rules.Sound.promoteNormalizeOk loss built.sound obligation.weights
                      obligation.mass obligation.pure obligation.related⟩ :
                    Built environment result (.promote (Code.normalizeOk source)) loss)).map
              fun built => built.2
  | _, _, _ => AdevPromoted.identity _

/-- A code arm that reads nothing and only cuts: no plan, no reading. -/
noncomputable def adevNothing {context : Ctx} {grade : Grade} {ty : Ty}
    (phrase : Phrase context (.code grade ty)) : AdevMotive phrase :=
  fun _ _ {_} _ => Refinement.identity _

/-- ADEV rule for `force`: forcing a direct `thunk body` transports `body`'s
plan unchanged via `Rules.Constructs.forceThunkSound`, while arbitrary higher-order
thunk values cut. -/
noncomputable def adevForce {context : Ctx} {grade : Grade} {ty : Ty} :
    (value : Phrase context (.val (.thunk grade ty))) →
      AdevInner value →
      AdevMotive (Phrase.force value)
  | .thunk _body, plan =>
      fun environment result {_} loss =>
        cut <| (plan environment result loss).map fun built =>
          ⟨Rules.Constructs.forceThunkInterp built.interpretation, built.generated,
            Rules.Constructs.forceThunkSound built.sound⟩
  | _, _ => adevNothing _

/-- ADEV rule for `foldM`: folding over `.listNil` transports `initial`'s plan
unchanged via `Rules.Constructs.foldMNilSound` once `step` is safe everywhere;
non-empty or runtime lists cut. -/
noncomputable def adevFoldM {context : Ctx} {grade : Grade} {row state : Ty}
    (initial : Phrase context (.code grade state))
    (step : Phrase (row :: state :: context) (.code grade state)) :
    (rows : Phrase context (.val (.list row))) →
      AdevMotive initial →
      AdevMotive (Phrase.foldM initial step rows)
  | .listNil, initPlan =>
      fun environment stateType {_} loss =>
        cut <| (andThen (initPlan environment stateType loss) fun built =>
          assume (Ch.Meaning.Safe step Set.univ) fun stepSafe =>
            (⟨Rules.Constructs.foldMNilInterp built.interpretation stepSafe, built.generated,
              Rules.Constructs.foldMNilSound stepSafe built.sound⟩ :
              Built environment stateType (Phrase.foldM initial step .listNil) loss)).map
          fun pair => pair.2
  | _, _ => adevNothing _

/-- ADEV rule for `superpose`: a finite nonempty key recognized by
`Exact.Enumerate.Superpose.infer` mixes the body's instantiated estimators via
`Rules.Constructs.superposeFiniteSound`; infinite or empty keys cut. -/
noncomputable def adevSuperpose {context : Ctx} {index ty : Ty}
    (countable : Key index) (body : Phrase (index :: context) (.code .sfin ty))
    (bodyPlan : AdevMotive body) : AdevMotive (Phrase.superpose countable body) :=
  match hInfer : RePPL.Inference.Exact.Enumerate.Superpose.infer countable with
  | none => adevNothing _
  | some fk =>
      match hVals : (RePPL.Inference.Exact.Enumerate.Superpose.FiniteKey.finite fk).values with
      | [] => adevNothing _
      | head :: tail =>
          fun environment result {_} loss =>
            cut <| (bodyPlan (FirstOrderContext.cons countable.firstOrder environment) result
                (loss.weaken index)).map fun built =>
              ⟨FirstOrderInterpretation.superpose (e := environment) countable built.interpretation,
                Rules.Constructs.superposeGenerated environment countable fk head tail built.generated,
                Rules.Constructs.superposeFiniteSound environment countable fk
                  (RePPL.Inference.Exact.Enumerate.Superpose.infer_key_eq hInfer) head tail hVals
                  loss built.sound⟩

/-- The fold's algebra. At each computation it offers the node as a cut and otherwise
applies the rule its head constructor names. -/
noncomputable def adevAlgebra : Phrase.Algebra (fun _ _ phrase => AdevStep phrase) where
  var := fun _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  roll := fun _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  unroll := fun _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  fold := fun _ _ _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  unit := ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  atomEq := fun _ _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  indexEq := fun _ _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  indexArith := fun _ _ _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  literal := fun _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  pair := fun _ _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  projectFirst := fun _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  projectSecond := fun _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  inl := fun _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  inr := fun _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  valueSumCases := fun _ _ _ _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  lam := fun _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  app := fun _ _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  ite := fun _ _ _ _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  nullary := fun _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  unary := fun _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  binary := fun _ _ _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  reduce := fun _ _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  tabulate := fun _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  tensorIndex := fun _ _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  dotGeneral := fun _ _ _ _ _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  scatterAdd := fun _ _ _ _ _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  argsNil := ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  argsCons := fun _ _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  thunk := fun _ body => ⟨PUnit.unit, body.plan, PUnit.unit⟩
  ret := fun value _ =>
    ⟨fun environment result {side} loss =>
        cut <|
          (valueSite value
              ((gradientRetSite (side := side)) value environment result loss.toLossData)).map
            Built.ofNode,
      PUnit.unit, AdevPromoted.identity _⟩
  prim := fun primitive arguments _ =>
    ⟨match primitive, arguments with
      | .uniform, .argsNil =>
          fun environment _ {side} loss =>
            cut <|
              assumeAlong loss.toLossData
                (fun curve _ =>
                  ∃ family : IntegralFamily uniform01,
                    (∀ step draw, family.integrand step draw = loss.value (curve step) draw) ∧
                      HasDominatedDifferenceQuotients family zero side)
                fun dominated =>
                  ⟨FirstOrderInterpretation.uniform (e := environment),
                    Code.Generated.uniform environment,
                    Rules.Sound.uniform environment loss dominated⟩
      | .require _, _ => adevNothing _, PUnit.unit, AdevPromoted.identity _⟩
  lift := fun _ source =>
    ⟨fun environment result {_} loss =>
        cut <| (source.plan environment result loss).map fun built =>
          ⟨FirstOrderInterpretation.lift built.interpretation, built.generated,
            Rules.Sound.lift built.sound⟩,
      PUnit.unit, AdevPromoted.identity _⟩
  bind := fun {_} {first} {_} {_} {_} source continuation sourceStep bodyStep =>
    ⟨Rules.Phantom.phantomOr (fun {_} code => AdevMotive code) phantomBuild source continuation
        fun environment result {side} loss =>
          cut <|
            match firstOrder? first with
            | some firstType =>
                refuseComparison continuation <|
                  let bound := FirstOrderContext.cons firstType.down environment
                  (andThen
                      (andThen (bodyStep.plan bound result (loss.weaken first)) fun later =>
                        sourceStep.plan environment firstType.down
                          (Rules.Loss.bind (environment := environment)
                            (firstType := firstType.down) loss later.interpretation later.generated
                            later.sound))
                      fun built =>
                        assumeAlong loss.toLossData
                          (fun curve dualInput =>
                            Rules.BindIntegrable built.2.interpretation built.1.interpretation
                              built.2.generated built.1.generated loss.toLossData curve dualInput
                              side)
                          fun integrable =>
                            bindDerivRule built.1 built.2 integrable).map
                    fun built => built.2
            | none =>
                (Refinement.identity
                  (BuiltAt (.bind source continuation)
                    (Rules.LossAt.ofLoss (env := environment) loss))).map
                  BuiltAt.toBuilt, PUnit.unit,
      adevPromoteBind source continuation sourceStep.inner⟩
  score := fun weight _ =>
    ⟨fun environment result {side} loss =>
        cut <|
          (valueSite weight
              ((gradientScoreSite (side := side)) weight environment result loss.toLossData)).map
            Built.ofNode,
      PUnit.unit, AdevPromoted.identity _⟩
  sumCases := fun {_} {left} {right} {_} {_} scrutinee firstBranch secondBranch _ leftStep rightStep =>
    ⟨fun environment result {side} loss =>
        cut <|
          match firstOrder? left, firstOrder? right with
          | some leftType, some rightType =>
              (andThen
                  ((leftStep.plan (FirstOrderContext.cons leftType.down environment) result
                      (loss.weaken left)).pair
                    (rightStep.plan (FirstOrderContext.cons rightType.down environment) result
                      (loss.weaken right)))
                  fun branches =>
                    valueSite scrutinee fun pure =>
                        assumeAlong loss.toLossData
                          (fun curve _ =>
                            Dual.Admissibility.Admissible side scrutinee pure (curve zero))
                          fun admissible =>
                            (⟨FirstOrderInterpretation.sumCases leftType.down rightType.down
                                (scrutinee := scrutinee) pure branches.1.interpretation
                                branches.2.interpretation,
                              Code.Generated.sumCases (environment := environment) leftType.down
                                rightType.down scrutinee pure branches.1.generated
                                branches.2.generated,
                              Rules.Sound.sumCases leftType.down rightType.down scrutinee pure
                                loss admissible branches.1.sound branches.2.sound⟩ :
                              Built environment result
                                (.sumCases scrutinee firstBranch secondBranch) loss)).map
                fun built => built.2
          | _, _ =>
              (Refinement.identity
                (BuiltAt (.sumCases scrutinee firstBranch secondBranch)
                  (Rules.LossAt.ofLoss (env := environment) loss))).map
                BuiltAt.toBuilt, PUnit.unit, AdevPromoted.identity _⟩
  superpose := fun countable body bodyStep =>
    ⟨adevSuperpose countable body bodyStep.plan, PUnit.unit, AdevPromoted.identity _⟩
  mem := fun _ _ _ => ⟨adevNothing _, PUnit.unit, AdevPromoted.identity _⟩
  memRec := fun _ _ _ _ _ _ => ⟨adevNothing _, PUnit.unit, AdevPromoted.identity _⟩
  vmap := fun _ _ _ _ => ⟨adevNothing _, PUnit.unit, AdevPromoted.identity _⟩
  force := fun value valueStep =>
    ⟨adevForce value valueStep.inner, PUnit.unit, AdevPromoted.identity _⟩
  promote := fun _ body => ⟨body.promoted, PUnit.unit, AdevPromoted.identity _⟩
  fail := ⟨adevNothing _, PUnit.unit, AdevPromoted.identity _⟩
  fix := fun _ _ _ _ => ⟨adevNothing _, PUnit.unit, AdevPromoted.identity _⟩
  rankFix := fun _ _ _ _ _ _ _ => ⟨adevNothing _, PUnit.unit, AdevPromoted.identity _⟩
  foldM := fun initial step rows initialStep _ _ =>
    ⟨adevFoldM initial step rows initialStep.plan, PUnit.unit, AdevPromoted.identity _⟩
  normalizeTotal := fun _ body => ⟨adevNothing _, body.plan, AdevPromoted.identity _⟩

/-- The fold's step at a phrase. -/
noncomputable def adevStep {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : AdevStep phrase :=
  Phrase.walk adevAlgebra phrase

run_meta addFoldUnfolding ``adevStep

/-- The fold itself: a phrase's plan. -/
@[trust_claim] noncomputable def adevBuild {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : AdevMotive phrase :=
  (adevStep phrase).plan

open Lean Meta in
/-- `adevBuild`'s step at a constructor: the arm's plan, its children folded back. -/
dsimproc [phrase_walk] adevBuild_step (adevBuild _) := fun e => withDefault do
  let args := e.getAppArgs
  unless (← isConstructorApp? (← whnfR args[2]!)).isSome do return .continue
  let some opened ← unfoldDefinition? (mkAppN (mkConst ``adevStep) (args.extract 0 3))
    | return .continue
  let plan := (opened.getAppArgs[3]!).beta (args.extract 3 args.size)
  return .visit <| plan.replace fun sub => Id.run do
    unless sub.isAppOf ``AdevStep.plan && sub.getAppNumArgs ≥ 4 do return none
    let child := sub.getAppArgs[3]!
    unless child.isAppOf ``adevStep do return none
    some (mkAppN (mkConst ``adevBuild) (child.getAppArgs ++ sub.getAppArgs.extract 4 sub.getAppNumArgs))

/-- A promoted body's plan. A promoted `normalizeOk` applies the normalization rule to its
inner program's plan, and every other promoted body is only a cut. -/
@[trust_claim] noncomputable def adevPromote {context : Ctx} {ty : Ty}
    (body : Phrase context (.code .sfin ty)) : AdevMotive (Phrase.promote body) :=
  (adevStep body).promoted

end RePPL.Inference.ADEV.Plan
