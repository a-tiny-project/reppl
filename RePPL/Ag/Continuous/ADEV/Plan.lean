import RePPL.Ag.Continuous.ADEV.Rules
import RePPL.Ag.Continuous.ADEV.Score
import RePPL.Ag.Continuous.ADEV.Phantom
import RePPL.Ch.TypeNotation
import Trust.Claim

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
case split over a type that is not first order, and a superposition, memo
table, map, thunk force, or recursion. Their premise is the whole `Built`.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous.ADEV

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Analysis.Real
open RePPL.Ch RePPL.Ch.Semantics

variable {side : Side}

/-- What the fold builds at one computation against one loss: the source
interpretation, the generated program, and its soundness. -/
structure Built {context : Ctx} {grade : Grade} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (program : Code context grade ty) (loss : Loss context result side) : Type where
  interpretation : Interpretation environment result program
  generated : Generated environment result
  sound : Sound interpretation generated loss

/-- Soundness reads the source only along a related curve near its origin,
where the curve stays in the loss's domain. So it moves to a second source
whose law agrees with the first there. -/
@[trust_claim] theorem Sound.transport_near {context : Ctx} {grade grade' : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {code : Code context grade ty} {code' : Code context grade' ty}
    {source : Interpretation environment result code}
    {source' : Interpretation environment result code'}
    {generated : Generated environment result} {loss : Loss context result side}
    (agree : AlongRelated (side := side) context loss.domain fun curve _ =>
      AgreeNear side (fun step => ⟦source⟧ (curve step)) (fun step => ⟦source'⟧ (curve step)))
    (sound : Sound source generated loss) : Sound source' generated loss := by
  intro curve dualInput related inside
  obtain ⟨objective, slope, near, derivative, estimates⟩ :=
    sound curve dualInput related inside
  refine ⟨objective, slope, ?_, derivative, estimates⟩
  obtain ⟨radius, positive, holds⟩ := NearZeroOn.and near (agree curve dualInput related inside)
  refine ⟨radius, positive, fun step small => ?_⟩
  have equal : ⟦source⟧ (curve (side.along step)) = ⟦source'⟧ (curve (side.along step)) := (holds step small).2
  show HasRealIntegral (⟦source'⟧ (curve (side.along step))) _ _
  rw [← equal]
  exact (holds step small).1

/-- Soundness moves between two sources whose laws agree on a domain that
contains the loss's. A rewrite that holds on that domain cuts through this. -/
@[trust_claim] theorem Sound.transport_on {context : Ctx} {grade grade' : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {code : Code context grade ty} {code' : Code context grade' ty}
    {source : Interpretation environment result code}
    {source' : Interpretation environment result code'}
    {generated : Generated environment result} {loss : Loss context result side}
    {domain : Env base context → Prop} (within : ∀ input, loss.domain input → domain input)
    (same : ∀ input, domain input → ⟦source⟧ input = ⟦source'⟧ input)
    (sound : Sound source generated loss) : Sound source' generated loss :=
  Sound.transport_near (fun _ _ _ inside =>
    let ⟨radius, positive, holds⟩ := inside
    ⟨radius, positive, fun step small => same _ (within _ (holds step small))⟩) sound

/-- Soundness moves between two sources with one kernel. -/
@[trust_claim] theorem Sound.transport {context : Ctx} {grade grade' : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {code : Code context grade ty} {code' : Code context grade' ty}
    {source : Interpretation environment result code}
    {source' : Interpretation environment result code'}
    {generated : Generated environment result} {loss : Loss context result side}
    (same : ∀ input, ⟦source⟧ input = ⟦source'⟧ input)
    (sound : Sound source generated loss) : Sound source' generated loss :=
  Sound.transport_on (domain := fun _ => True) (fun _ _ => trivial) (fun input _ => same input)
    sound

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

/-- Whether a value of a type can move along a related curve: whether the type
mentions a real, a nonnegative real or a positive real anywhere. The relation
holds every other type's curves constant near zero. The flag decides only
whether the fold refuses a comparison by name. It does not decide soundness: a
comparison the scan passes keeps its admissibility premise, which Lean still
checks. -/
def Ty.moves : Ty → Bool
  | .real | .nnreal | .positive => true
  | .unit | .bool | .atom | .nat | .unitInterval | .index _ => false
  | .product left right | .sum left right | .arrow left right =>
      Ty.moves left || Ty.moves right
  | .tensor _ element | .list element | .thunk _ element => Ty.moves element

/-- Whether a variable moves along a related curve, read from its type. -/
def varMoves {context : Ctx} {ty : Ty} (_ : Var context ty) : Bool := Ty.moves ty

/-- Whether a variable is one of the `bound` innermost binders of its context. -/
def withinBinders : {context : Ctx} → {ty : Ty} → Var context ty → Nat → Bool
  | _, _, .head, bound => 0 < bound
  | _, _, .tail rest, bound + 1 => withinBinders rest bound
  | _, _, .tail _, 0 => false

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

open ComparisonScan in
/-- The scan of a binary row from its operands' scans: a comparison compares
them, and every other row joins them. -/
def BinaryOp.comparisonScan : {left right result : Ty} → BinaryOp left right result →
    ComparisonScan → ComparisonScan → ComparisonScan
  | _, _, _, .intervalLt => compare
  | _, _, _, .realAdd => join
  | _, _, _, .realMul => join
  | _, _, _, .realSub => join
  | _, _, _, .realDiv => join
  | _, _, _, .realLt => compare
  | _, _, _, .nnrealAdd => join
  | _, _, _, .nnrealMul => join
  | _, _, _, .positiveAdd => join
  | _, _, _, .positiveAddNNReal => join
  | _, _, _, .positiveMul => join
  | _, _, _, .positiveDiv => join
  | _, _, _, .realDivPositive => join
  | _, _, _, .natEq => join
  | _, _, _, .natAdd => join
  | _, _, _, .natSub => join
  | _, _, _, .natLt => join

/-- Only C1's checked call view can hide a decoder from the comparison scan. -/
private def categoricalThresholdCut {context : Ctx} : {judgment : Judgment} → Phrase context judgment → Bool
  | .code .prob (.index [count]), program =>
      if nonzero : count ≠ 0 then
        letI : NeZero count := ⟨nonzero⟩; (RePPL.Distributions.Categorical.view? program).isSome
      else false
  | _, _ => false
example : categoricalThresholdCut (.ret (.var .head) : Code [.index [0]] .prob (.index [0])) = false := rfl
example : categoricalThresholdCut ((RePPL.Distributions.Categorical.code 2 (.var .head) :
    Code [.tensor [2] .nnreal] .prob (.index [2])).lift) = false := rfl

open ComparisonScan in
/-- Scan a phrase for a comparison whose operands mention one of the `bound`
innermost variables and a variable that moves. Each binder the scan passes adds
one. -/
@[trust_claim] def comparisonScan : {context : Ctx} → {judgment : Judgment} → (bound : Nat) →
    Phrase context judgment → ComparisonScan
  | _, _, bound, .var index => ⟨withinBinders index bound, varMoves index, false⟩
  | _, _, _, .unit => closed
  | _, _, _, .bool _ => closed
  | _, _, _, .atom _ => closed
  | _, _, bound, .atomEq left right => join (comparisonScan bound left) (comparisonScan bound right)
  | _, _, bound, .indexEq left right => join (comparisonScan bound left) (comparisonScan bound right)
  | _, _, bound, .indexArith _ left right => join (comparisonScan bound left) (comparisonScan bound right)
  | _, _, _, .nat _ => closed
  | _, _, _, .real _ => closed
  | _, _, _, .nnrat _ => closed
  | _, _, _, .positive _ => closed
  | _, _, _, .nullary _ => closed
  | _, _, _, .interval _ => closed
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
  | _, _, _, .listNil => closed
  | _, _, bound, .listCons head tail => join (comparisonScan bound head) (comparisonScan bound tail)
  | _, _, bound, .listView child => comparisonScan bound child
  | _, _, bound, .listFold step initial values =>
      join (comparisonScan bound step)
        (join (comparisonScan bound initial) (comparisonScan bound values))
  | _, _, _, .argsNil => closed
  | _, _, bound, .argsCons first rest =>
      join (comparisonScan bound first) (comparisonScan bound rest)
  | _, _, bound, .ret value => comparisonScan bound value
  | _, _, bound, .realFn _ argument => comparisonScan bound argument
  | _, _, bound, .prim _ arguments => comparisonScan bound arguments
  | _, _, bound, .lift body => comparisonScan bound body
  | _, _, bound, .bind source body =>
      if categoricalThresholdCut (.bind source body) then comparisonScan bound source
      else join (comparisonScan bound source) (comparisonScan (bound + 1) body)
  | _, _, bound, .score weight => comparisonScan bound weight
  | _, _, bound, .normalize body => comparisonScan bound body
  | _, _, bound, .sumCases scrutinee left right =>
      join (comparisonScan bound scrutinee)
        (join (comparisonScan (bound + 1) left) (comparisonScan (bound + 1) right))
  | _, _, bound, .superpose _ body => comparisonScan (bound + 1) body
  | _, _, bound, .mem _ body => comparisonScan (bound + 1) body
  | _, _, bound, .vmap values body =>
      join (comparisonScan bound values) (comparisonScan (bound + 1) body)
  | _, _, bound, .thunk body => comparisonScan bound body
  | _, _, bound, .force value => comparisonScan bound value
  | _, _, bound, .recur body => comparisonScan (bound + 1) body
termination_by structural _ _ _ phrase => phrase

/-- Refuse a bind whose continuation compares the bound value, or a variable
bound beneath it, with a value that moves, and otherwise plan it. -/
def refuseComparison {context : Ctx} {first : Ty} {judgment : Judgment} {Result : Type}
    (continuation : Phrase (first :: context) judgment) (plan : Refinement.{1, 1} Result) :
    Refinement.{1, 1} Result :=
  if (comparisonScan 1 continuation).comparesBound then missing comparisonRule else plan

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
def within {context : Ctx} {grade : Grade} {ty : Ty} {Result : Type}
    (node : Code context grade ty) (count limit : Nat) (plan : Refinement.{1, 1} Result) :
    Refinement.{1, 1} Result :=
  if count ≤ limit then plan
  else { Premise := WidthBeyond node count limit, reconstruct := fun absent => nomatch absent }

/-! ### Value sites -/

/-- Offer the whole result as the premise's alternative, at the fold's
universes. A registered summary supplies that alternative. -/
def cut {Result : Type} (plan : Refinement.{1, 1} Result) : Refinement.{1, 1} Result :=
  plan.withCut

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

/-- Plan a value's source and dual evidence, then the rest of the site. -/
noncomputable def valueSite {context : Ctx} {ty : Ty} {Result : Type}
    (environment : FirstOrderContext context) (result : FirstOrder ty) (value : context ⊢ ty)
    (rest : ValueEvidence environment result value →
      ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder result)
        (dualValue value) → Refinement.{1, 1} Result) :
    Refinement.{1, 1} Result :=
  (andThen ((ValueEvidence.build? environment result value).pair
      (dualEvidence? environment result value))
    fun evidence => rest evidence.1 evidence.2).map fun built => built.2

/-- Leave one proposition as the premise and finish with its proof. -/
def assume {Result : Type} (claim : Prop) (finish : claim → Result) :
    Refinement.{1, 1} Result where
  Premise := PLift claim
  reconstruct := fun proof => finish proof.down

/-- Leave a property along related curves in the loss's domain as the premise.
The loss is matched first, so a plan built at a concrete loss states the
domain that loss carries, not a projection of it. -/
def assumeAlong {context : Ctx} {ty : Ty} {result : FirstOrder ty} {Result : Type}
    (loss : Loss context result side)
    (property : (selection.Carrier → Env base context) → Env base (dualCtx context) → Prop)
    (finish : AlongRelated (side := side) context loss.domain property → Result) :
    Refinement.{1, 1} Result :=
  match loss, finish with
  | { domain, .. }, finish => assume (AlongRelated (side := side) context domain property) finish

/-! ### The fold -/

/-- What one step of the fold delivers at each judgment. A computation delivers
its plan against every loss, and a value or an argument tuple nothing: a value
is planned at the site that uses it. -/
def AdevMotive {context : Ctx} : {judgment : Judgment} → Phrase context judgment → Type 1
  | .code _ ty, program => (environment : FirstOrderContext context) →
      (result : FirstOrder ty) → ∀ {side : Side}, (loss : Loss context result side) →
        Refinement.{1, 1} (Built environment result program loss)
  | .val _, _ => PUnit.{2}
  | .args _, _ => PUnit.{2}

/-! ### The phantom site -/

/-- The phantom rule at its recognized site: the rule's premise along the
loss's domain. -/
noncomputable def phantomRule {context : Ctx} {ty : Ty} {value : (context, 𝕀) ⊢ ty}
    (site : PhantomSite value) (environment : FirstOrderContext context) (result : FirstOrder ty)
    (loss : Loss context result side)
    (boundarySource : ValueEvidence environment .real site.boundary)
    (boundaryDual : ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder .real)
      (dualValue site.boundary))
    (thenSource : ValueEvidence environment result site.thenValue)
    (thenDual : ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder result)
      (dualValue site.thenValue))
    (elseSource : ValueEvidence environment result site.elseValue)
    (elseDual : ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder result)
      (dualValue site.elseValue)) :
    Refinement.{1, 1}
      (Built environment result (.bind (.prim .uniform .argsNil) (.ret value)) loss) :=
  assumeAlong loss (fun curve _ =>
      PhantomAdmissible (side := side) site environment result boundarySource thenSource
        elseSource curve)
    fun admissible =>
      ⟨site.interpretation environment result boundarySource thenSource elseSource,
        Generated.phantom site.boundary site.thenValue site.elseValue boundaryDual thenDual
          elseDual,
        Sound.phantom site environment result boundarySource thenSource elseSource boundaryDual
          thenDual elseDual loss admissible⟩

/-- A uniform draw bound into a comparison of the draw with a boundary: the
value sites of the boundary and both branches, then the phantom rule. -/
noncomputable def phantomBuild {context : Ctx} {ty : Ty} {value : (context, 𝕀) ⊢ ty}
    (site : PhantomSite value) :
    AdevMotive (Phrase.bind (.prim .uniform .argsNil) (.ret value) : Code context _ ty) :=
  fun environment result {_} loss =>
    cut <| valueSite environment .real site.boundary fun boundarySource boundaryDual =>
      valueSite environment result site.thenValue fun thenSource thenDual =>
        valueSite environment result site.elseValue fun elseSource elseDual =>
          phantomRule site environment result loss boundarySource boundaryDual thenSource
            thenDual elseSource elseDual

/-- The fold itself. At each computation it offers the node as a cut and
otherwise applies the rule its head constructor names. -/
@[trust_claim] noncomputable def adevBuild : {context : Ctx} → {judgment : Judgment} →
    (phrase : Phrase context judgment) → AdevMotive phrase
  | _, .val _, _ => PUnit.unit
  | _, .args _, _ => PUnit.unit
  | _, _, .ret value => fun environment result {side} loss =>
      cut <| valueSite environment result value fun source dual =>
        assumeAlong loss (fun curve _ =>
            Admissible side value source.pure (curve zero))
          fun admissible =>
            ⟨Interpretation.ret value source.measurable, Generated.ret value dual,
              Sound.ret value source dual loss admissible⟩
  | _, _, .realFn function argument => fun environment _ {side} loss =>
      cut <| valueSite environment .real argument fun source dual =>
        assumeAlong loss (fun curve dualInput =>
            Admissible side argument source.pure (curve zero) ∧
              RealFunction.Smooth function ((dualValue argument).eval base dual.pure dualInput).1)
          fun smooth =>
            ⟨Interpretation.realFn function argument source.measurable,
              Generated.realFn (environment := environment) function argument dual,
              Sound.realFn function argument source dual loss smooth⟩
  | _, _, .prim .uniform .argsNil => fun environment _ {side} loss =>
      cut <|
        assumeAlong loss (fun curve _ =>
            ∃ family : IntegralFamily uniform01,
              (∀ step draw, family.integrand step draw = loss.value (curve step) draw) ∧
                HasDominatedDifferenceQuotients family zero side)
          fun dominated =>
            ⟨Interpretation.uniform environment, Generated.uniform environment,
              Sound.uniform environment loss dominated⟩
  | _, _, .lift source => fun environment result {side} loss =>
      cut <| (adevBuild source environment result loss).map fun built =>
        ⟨Interpretation.lift built.interpretation, built.generated, Sound.lift built.sound⟩
  | _, _, .bind (first := first) source continuation =>
      phantomOr (fun {_} code => AdevMotive code) phantomBuild source continuation
      fun environment result {side} loss =>
      cut <|
      match firstOrder? first with
      | some firstType =>
          refuseComparison continuation <|
          let bound := FirstOrderContext.cons firstType.down environment
          (andThen (andThen (adevBuild continuation bound result (loss.weaken first))
              fun later =>
                adevBuild source environment firstType.down
                  (Loss.bind (environment := environment) (firstType := firstType.down) loss
                    later.interpretation later.generated later.sound))
            fun built =>
              assumeAlong loss (fun curve dualInput =>
                  BindIntegrable built.2.interpretation built.1.interpretation
                    built.2.generated built.1.generated loss.toLossData curve dualInput side)
                fun integrable =>
                  (⟨Interpretation.bind built.2.interpretation built.1.interpretation,
                    Generated.bind built.2.generated built.1.generated,
                    Sound.bind loss built.1.sound built.2.sound integrable⟩ :
                      Built environment result (.bind source continuation) loss)).map
            fun built => built.2
      | none => Refinement.identity _
  | _, _, .score weight => fun environment _ {side} loss =>
      cut <| valueSite environment .nnreal weight fun source dual =>
        assumeAlong loss (fun curve _ =>
            Admissible side weight source.pure (curve zero))
          fun admissible =>
            ⟨Interpretation.score weight source.measurable,
              Generated.score (environment := environment) weight dual,
              Sound.score weight source dual loss admissible⟩
  | context, _, .normalize source => fun environment result {side} loss =>
      cut <|
        (andThen (adevBuild source environment result loss) fun built =>
          given fun (weights : UnnormalizedMass built.interpretation) =>
            given fun (mass : dualCtx context ⊢ Jet) =>
              given fun
                  (massEvidence : ValueEvidence (dual_firstOrderContext environment)
                    jetFirstOrder mass) =>
                  assumeAlong loss (fun curve dualInput =>
                      Related side .real (fun step => (weights.mass (curve step)).toReal)
                        (mass.eval base massEvidence.pure dualInput))
                    fun massRelated =>
                      (⟨built.interpretation.normalize weights.normalizable,
                        built.generated.normalize mass massEvidence,
                        Sound.normalize loss built.sound weights mass massEvidence
                          massRelated⟩ :
                        Built environment result (.normalize source) loss)).map
          fun built => built.2
  | _, _, .sumCases (left := left) (right := right) scrutinee firstBranch secondBranch =>
      fun environment result {side} loss =>
      cut <|
      match firstOrder? left, firstOrder? right with
      | some leftType, some rightType =>
          (andThen ((adevBuild firstBranch (FirstOrderContext.cons leftType.down environment)
                result (loss.weaken left)).pair
              (adevBuild secondBranch (FirstOrderContext.cons rightType.down environment) result
                (loss.weaken right))) fun branches =>
            valueSite environment (.sum leftType.down rightType.down) scrutinee
              fun source dual =>
                assumeAlong loss (fun curve _ =>
                    Admissible side scrutinee source.pure (curve zero))
                  fun admissible =>
                    (⟨Interpretation.sumCases leftType.down rightType.down scrutinee
                        source.measurable branches.1.interpretation branches.2.interpretation,
                      Generated.sumCases (environment := environment) leftType.down
                        rightType.down scrutinee dual branches.1.generated branches.2.generated,
                      Sound.sumCases leftType.down rightType.down scrutinee source dual loss
                        admissible branches.1.sound branches.2.sound⟩ :
                      Built environment result (.sumCases scrutinee firstBranch secondBranch)
                        loss)).map
            fun built => built.2
      | _, _ => Refinement.identity _
  | _, _, .prim (.categorical _ _ _) _ => fun _ _ {_} _ => Refinement.identity _
  | _, _, .superpose _ _ => fun _ _ {_} _ => Refinement.identity _
  | _, _, .mem _ _ => fun _ _ {_} _ => Refinement.identity _
  | _, _, .vmap _ _ => fun _ _ {_} _ => Refinement.identity _
  | _, _, .force _ => fun _ _ {_} _ => Refinement.identity _
  | _, _, .recur _ => fun _ _ {_} _ => Refinement.identity _
termination_by structural _ _ phrase => phrase

end RePPL.Ag.Continuous.ADEV
