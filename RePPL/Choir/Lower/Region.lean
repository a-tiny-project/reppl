module
import RePPL.Meta.ArmEquations

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Syntax.GradeCoherence
public import RePPL.Choir.Lower.Thunk
public import RePPL.Distributions.Categorical.Code
public import RePPL.Ch.Surface.Derived.Normalize
public import RePPL.Ch.Surface.Derived.WeightQuotient
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! Finite measure regions: a mass and an exact sampler for each.

A region is the body of the total normalizer: code whose law is a finite measure built
from finitely many discrete choices and scores. `build` reads a region together
with a density, the weight the rest of the computation puts on the region's
result, and returns two terms: the region's mass under that density, a
nonnegative value, and a probability code that samples the region's law tilted
by the density. At every environment the tilted law is the mass times the
sampler's law (`RePPL.Choir.Dialect.Region.build_answers`), with no positivity premise:
at mass zero the equation forces the tilted law to zero, and only the sampler is
left free, so any probability code answers.

So a bind needs no source rows. Its body is built at the outer density, and the
body's mass becomes the density its source is built at. A categorical source,
the primitive or the library's call (`Categorical.call?`, the view the lowering
fuses), and a finite superposition draw a lane from the tabulated weights; a sum case
splits on its scrutinee; a map multiplies its lanes' masses when the density
ignores the mapped tensor; and a nested `normalizeOk` divides its mass by its own
untilted mass, so its scores never reach the enclosing region. A continuous
draw stays in a region only where nothing weighs its result.

`sample` is a region's sampler at density one. Public `build` checks the
supported syntax in the source and density before its internal worker runs.
Values construct no suspensions, and nested normalization uses precisely the
`normalizeOk` projection; arbitrary escaping thunks and the old partial
normalizer are refused.

`rewrite` classifies a bound `normalizeTotal` by the region's finite mass,
then rewrites each selected original arm. It substitutes zeroMass in the zero
arm and the sampler thunk in the positive arm; a protected thunk can only be
forced. The infinite arm is never visited. The spine is binds, cases, maps and
lifts, and partial normalization or escaping tags have named refusals.
Regional expansion spends the existing regionWork budget before materialization,
including generated classifier continuations and every further sampler occurrence.
Original-source admission and spine observations have their own phase-derived
bound, including variable-index and role-lookup layers. Sampler capacity is
retained even when identity sharing reuses the original subtree. A program
it rewrites can still meet a typed refusal of the native compile,
which counts the workspace, frames and prefix sums itself.

`prepareRegions` is what the lowering prepares a program with. It copies the
program's thunks (`Thunk.prepare`), and only when that is refused does it
rewrite the regions first, so a program that lowers with its thunks copied
lowers as before (`prepareRegions_of_lowerable`). Every categorical draw a
sampler generates requires a positive total: the native call refuses, rather
than answers, a draw whose weights are not finite and nonnegative or whose total
is not finite and positive.
-/

set_option autoImplicit false

namespace RePPL.Choir.Region

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.GradeCoherence RePPL.Ch.Syntax.Type
open RePPL.Ch.Syntax.Type.Domain hiding nonzero positive

/-- Whether a phrase holds a `thunk`, `force`, `mem`, `recur`, `promote`, `fail`,
`fix`, `foldM` or `normalizeTotal` anywhere. A region refuses each. A suspension's law is not a finite
measure the builders read, and a forced thunk could hide a continuous draw that a density weighs.
A `fail`'s law is the zero measure, which is finite, but no builder arm reads it: each arm needs a
sampler, and a probability code holds no `fail`. A `fail` on the spine, outside every region, is
the rewrite's leaf to keep, by `IsFail`. -/
def _root_.RePPL.Choir.Dialect.Region.suspends :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .var _ => false
  | _, _, .unit => false
  | _, _, .atomEq left right => suspends left || suspends right
  | _, _, .indexEq left right => suspends left || suspends right
  | _, _, .indexArith _ left right => suspends left || suspends right
  | _, _, .literal _ _ => false
  | _, _, .pair left right => suspends left || suspends right
  | _, _, .projectFirst child => suspends child
  | _, _, .projectSecond child => suspends child
  | _, _, .inl child => suspends child
  | _, _, .inr child => suspends child
  | _, _, .valueSumCases scrutinee left right =>
      suspends scrutinee || (suspends left || suspends right)
  | _, _, .lam body => suspends body
  | _, _, .app function argument => suspends function || suspends argument
  | _, _, .ite condition left right => suspends condition || (suspends left || suspends right)
  | _, _, .nullary _ => false
  | _, _, .unary _ child => suspends child
  | _, _, .binary _ left right => suspends left || suspends right
  | _, _, .reduce _ _ child => suspends child
  | _, _, .tabulate body => suspends body
  | _, _, .tensorIndex tensor index => suspends tensor || suspends index
  | _, _, .dotGeneral _ _ _ lhs rhs => suspends lhs || suspends rhs
  | _, _, .scatterAdd _ baseTensor indices updates =>
      suspends baseTensor || (suspends indices || suspends updates)
  | _, _, .roll child => suspends child
  | _, _, .unroll child _ => suspends child
  | _, _, .fold algebra tree _ => suspends algebra || suspends tree
  | _, _, .argsNil => false
  | _, _, .argsCons first rest => suspends first || suspends rest
  | _, _, .ret value => suspends value
  | _, _, .prim _ arguments => suspends arguments
  | _, _, .lift body => suspends body
  | _, _, .bind source body => suspends source || suspends body
  | _, _, .score weight => suspends weight
  | _, _, .sumCases scrutinee left right => suspends scrutinee || (suspends left || suspends right)
  | _, _, .superpose _ body => suspends body
  | _, _, .mem _ _ => true
  | _, _, .memRec _ _ _ _ => true
  | _, _, .vmap values body => suspends values || suspends body
  | _, _, .thunk _ => true
  | _, _, .force _ => true
  | _, _, .promote _ => true
  | _, _, .fail => true
  | _, _, .fix _ _ => true
  | _, _, .rankFix _ _ _ _ => true
  | _, _, .foldM _ _ _ => true
  | _, _, .normalizeTotal _ => true
termination_by structural _ _ phrase => phrase

arm_equations RePPL.Choir.Dialect.Region.suspends

/-- The type a judgment's phrase produces: a code's result and a value's type.
An argument tuple is never a region, so its entry is a placeholder. -/
@[reducible] def _root_.RePPL.Choir.Dialect.Region.produces : Judgment → Ty
  | .val ty => ty
  | .code _ ty => ty
  | .args _ => .unit

/-- What `build` returns for a region: its mass under the density, and a
probability code that samples its law tilted by the density. -/
abbrev _root_.RePPL.Choir.Dialect.Region.Built (context : Ctx) (result : Ty) : Type :=
  Val context (.real .nonneg) × Code context .prob result

/-- The density one. -/
def _root_.RePPL.Choir.Dialect.Region.one {context : Ctx} : Val context (.real .nonneg) := ch% 1

/-- A categorical draw's weight tensor, from its argument tuple. -/
def _root_.RePPL.Choir.Dialect.Region.argumentWeights {context : Ctx} {shape : Shape} :
    Args context [.tensor shape (.real .nonneg)] → Val context (.tensor shape (.real .nonneg))
  | .argsCons weights _ => weights

/-- The weights of a categorical draw tilted by a density on its lane. -/
def _root_.RePPL.Choir.Dialect.Region.tilt {context : Ctx} {count : Nat}
    (weights : Val context (.tensor [count] (.real .nonneg)))
    (density : Val (.index [count] :: context) (.real .nonneg)) :
    Val context (.tensor [count] (.real .nonneg)) :=
  let read := RePPL.Distributions.Categorical.Code.effective weights
  let factor := density.rename (Renaming.lift (Renaming.weaken (.tensor [count] (.real .nonneg))))
  ch% let row := read
      tabulate fun index => row[index] * factor

def _root_.RePPL.Choir.Dialect.Region.draw {context : Ctx} (count : Nat) (nonzero : NeZero count)
    (weights : Val context (.tensor [count] (.real .nonneg))) :
    Code context .prob (.index [count]) :=
  letI := nonzero
  .bind (.prim (.require (.positiveTotal [count])) (.argsCons weights .argsNil))
    (RePPL.Distributions.Categorical.Code.code count (.var .head))

/-- A categorical source under a density: the tilted weights' total over the
weights' total is the mass, and the draw from the tilted weights samples. -/
def _root_.RePPL.Choir.Dialect.Region.categorical {context : Ctx} (count : Nat)
    (nonzero : NeZero count) (weights : Val context (.tensor [count] (.real .nonneg)))
    (density : Val (.index [count] :: context) (.real .nonneg)) :
    Dialect.Region.Built context (.index [count]) :=
  let tilted := Dialect.Region.tilt weights density
  let read := RePPL.Distributions.Categorical.Code.effective weights
  (Code.weightQuotient (.reduce .sum (.real .nonneg rfl) tilted) Renaming.id
    (.reduce .sum (.real .nonneg rfl) read), Dialect.Region.draw count nonzero tilted)

/-- A superposition over `[count]` lanes from its body's built lane: the lanes'
masses add, and the sampler draws a lane by its mass, then samples the lane. -/
def _root_.RePPL.Choir.Dialect.Region.superposition {context : Ctx} {result : Ty} (count : Nat)
    (nonzero : NeZero count) (built : Dialect.Region.Built (.index [count] :: context) result) :
    Dialect.Region.Built context result :=
  let laneMass := built.1
  let laneSampler := built.2
  (ch% sum (tabulate fun (index : Fin [count]) => laneMass), ch% do
    let index ← Dialect.Region.draw count nonzero (tabulate fun (index : Fin [count]) => laneMass)
    laneSampler)

/-- A map from its body's mass and sampler at density one, under a density
`outer` that ignores the mapped tensor: the lanes' masses multiply, and the
sampler maps the body's sampler. -/
def _root_.RePPL.Choir.Dialect.Region.product {context : Ctx} {shape : Shape} {argument result : Ty}
    (values : Val context (.tensor shape argument)) (outer : Val context (.real .nonneg))
    (built : Dialect.Region.Built (argument :: context) result) :
    Dialect.Region.Built context (.tensor shape result) :=
  let laneMass := (built.1.rename (Renaming.lift (Renaming.weaken (.index shape)))).instantiate
    (ch% index ⊢ values[index])
  (ch% outer * product (tabulate fun (index : Fin shape) => laneMass),
    ch% vmap values fun value => built.2)

/-- A density with its newest binder dropped, when nothing reads that binder
and the rest is pure: the factor a draw whose result nothing weighs passes on. -/
def _root_.RePPL.Choir.Dialect.Region.ignored {context : Ctx} {bound : Ty}
    (density : Val (bound :: context) (.real .nonneg)) : Option (Val context (.real .nonneg)) :=
  (PartialRenaming.dropHead? density).bind fun outer => if outer.admitted then some outer else none

/-- A library categorical call, built as the primitive at the call's weights.
The call's own uniform draw and decoder are never read. -/
def _root_.RePPL.Choir.Dialect.Region.called {context : Ctx} {judgment : Judgment}
    {phrase : Phrase context judgment} (call : RePPL.Distributions.Categorical.Code.Call phrase)
    (density : Val (Dialect.Region.produces judgment :: context) (.real .nonneg)) :
    Dialect.Region.Built context (Dialect.Region.produces judgment) :=
  match call with
  | ⟨count, nonzero, weights, sameJudgment, _⟩ => by
      subst sameJudgment
      exact Dialect.Region.categorical count nonzero weights density

/-- A nested normalizer keeps the tilted sampler and divides its mass by
the untilted mass. A zero untilted mass returns zero. -/
def _root_.RePPL.Choir.Dialect.Region.normalized {context : Ctx} {result : Ty}
    (tilted untilted : Dialect.Region.Built context result) : Dialect.Region.Built context result :=
  (Code.weightQuotient tilted.1 Renaming.id untilted.1, tilted.2)

/-- The finite region syntax. Values and primitive arguments construct no
suspensions; free higher-order variables and pure applications remain allowed.
The total normalizer's projection is the one supported nested normalization.
Its fixed continuation is recognized by the syntax owner's shared view. -/
def _root_.RePPL.Choir.Dialect.Region.supported :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .ret value => !Dialect.Region.suspends value
  | _, _, .score weight => !Dialect.Region.suspends weight
  | _, _, .prim _ arguments => !Dialect.Region.suspends arguments
  | _, _, .lift body => supported body
  | _, _, .bind (left := left) (first := first) source body =>
      match left, first, source, body with
      | _, _, .normalizeTotal region, continuation =>
          match Code.okTail? continuation with
          | none => false
          | some _ => supported region
      | _, _, source, body => supported source && supported body
  | _, _, .sumCases scrutinee left right =>
      !Dialect.Region.suspends scrutinee && (supported left && supported right)
  | _, _, .superpose _ body => supported body
  | _, _, .vmap values body => !Dialect.Region.suspends values && supported body
  | _, _, _ => false
termination_by structural _ _ phrase => phrase

structure _root_.RePPL.Choir.Dialect.Region.LiftedCall {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) where
  count : Nat
  nonzero : NeZero count
  weights : Val context (.tensor [count] (.real .nonneg))
  sameJudgment : judgment = .code .sfin (.index [count])
  original : Code context .sfin (.index [count])
  same : HEq phrase original
  coherent : GradeCoherent original (@RePPL.Distributions.Categorical.Code.code context count nonzero weights)
  weightsAllowed : Dialect.Region.supported phrase = true → Dialect.Region.suspends weights = false

structure _root_.RePPL.Choir.Dialect.Region.LiftedTail {context : Ctx} {bound : Ty} {grade : Grade} {result : Ty}
    (body : Code (bound :: context) grade result) where
  probability : Code (bound :: context) .prob result
  coherent : GradeCoherent body probability
  tail : RePPL.Distributions.Categorical.Code.Tail probability

def _root_.RePPL.Choir.Dialect.Region.liftedTail? {context : Ctx} {bound : Ty} :
    {grade : Grade} →
      {result : Ty} →
      (body : Code (bound :: context) grade result) →
      Option (Dialect.Region.LiftedTail body)
  | _, _, .bind (left := left) (right := right) source body =>
      if sameLeft : left = .sfin then
        if sameRight : right = .sfin then by
          subst sameLeft sameRight
          exact match source, body with
          | .lift source, .lift body =>
              (RePPL.Distributions.Categorical.Code.tail? (Phrase.bind source body)).map fun tail =>
                ⟨Phrase.bind source body, .bind (.lift _) (.lift _), tail⟩
          | _, _ => none
        else none
      else none
  | _, _, _ => none

def _root_.RePPL.Choir.Dialect.Region.LiftedCall.ofTail {context : Ctx} {bound result : Ty}
    {grade : Grade} (weights : Val context bound) (body : Code (bound :: context) grade result)
    (view : Dialect.Region.LiftedTail body) :
    Dialect.Region.LiftedCall (Phrase.bind (.lift (.ret weights)) body) := by
  obtain ⟨probability, bodyCoherent, tail⟩ := view
  obtain ⟨count, nonzero, rfl, _, rfl, same⟩ := tail
  let original := Phrase.bind (.lift (.ret weights)) body
  have coherent : GradeCoherent original (Phrase.bind (.ret weights) probability) :=
    .bind (.lift _) bodyCoherent
  have sameProbability : Phrase.bind (.ret weights) probability =
      @RePPL.Distributions.Categorical.Code.code context count nonzero weights :=
    congrArg (fun rest => Phrase.bind (.ret weights) rest) (eq_of_heq same)
  refine ⟨count, nonzero, weights, rfl, original, HEq.rfl, sameProbability ▸ coherent, ?_⟩
  intro allowed
  change (!Dialect.Region.suspends weights && _) = true at allowed
  have head := ((Bool.and_eq_true _ _).mp allowed).1
  cases found : Dialect.Region.suspends weights with
  | false => rfl
  | true => simp only [found, Bool.not_true, Bool.false_eq_true] at head

def _root_.RePPL.Choir.Dialect.Region.liftedCall? {context : Ctx} :
    {judgment : Judgment} →
      (phrase : Phrase context judgment) →
      Option (Dialect.Region.LiftedCall phrase)
  | _, .bind (.lift (.ret weights)) body =>
      (Dialect.Region.liftedTail? body).map (Dialect.Region.LiftedCall.ofTail weights body)
  | _, _ => none

def _root_.RePPL.Choir.Dialect.Region.calledLifted {context : Ctx} {judgment : Judgment}
    {phrase : Phrase context judgment} (call : Dialect.Region.LiftedCall phrase)
    (density : Val (Dialect.Region.produces judgment :: context) (.real .nonneg)) :
    Dialect.Region.Built context (Dialect.Region.produces judgment) :=
  match call with
  | ⟨count, nonzero, weights, sameJudgment, _, _, _, _⟩ => by
      subst sameJudgment
      exact Dialect.Region.categorical count nonzero weights density

def _root_.RePPL.Choir.Dialect.Region.drawOverhead : Nat :=
  (Dialect.Region.draw 1 inferInstance
    (.var .head : Val [.tensor [1] (.real .nonneg)] (.tensor [1] (.real .nonneg)))).size - 1

theorem _root_.RePPL.Choir.Dialect.Region.size_draw {context : Ctx} {count : Nat}
    (nonzero : NeZero count) (weights : Val context (.tensor [count] (.real .nonneg))) :
    (Dialect.Region.draw count nonzero weights).size =
      weights.size + Dialect.Region.drawOverhead := by
  simp only [Dialect.Region.drawOverhead, Dialect.Region.draw,
    RePPL.Distributions.Categorical.Code.size_code, Phrase.size]

def _root_.RePPL.Choir.Dialect.Region.readCall {context : Ctx} :
    {judgment : Judgment} → (phrase : Phrase context judgment) →
      Nat × Option
        (RePPL.Distributions.Categorical.Code.Call phrase ⊕ Dialect.Region.LiftedCall phrase)
  | .code .prob (.index [_]), phrase =>
      (Dialect.Region.drawOverhead + 64,
        (RePPL.Distributions.Categorical.Code.call? phrase).map Sum.inl)
  | .code .sfin (.index [_]), phrase =>
      (Dialect.Region.drawOverhead + 80, (Dialect.Region.liftedCall? phrase).map Sum.inr)
  | _, _ => (1, none)

def _root_.RePPL.Choir.Dialect.Region.recognized {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment)
    (density : Val (Dialect.Region.produces judgment :: context) (.real .nonneg))
    (otherwise : Unit → Option (Dialect.Region.Built context (Dialect.Region.produces judgment))) :
    Option (Dialect.Region.Built context (Dialect.Region.produces judgment)) :=
  match (Dialect.Region.readCall phrase).2 with
  | some (.inl call) => some (Dialect.Region.called call density)
  | some (.inr call) => some (Dialect.Region.calledLifted call density)
  | none => otherwise ()

/-- Internal construction after the supported-fragment check. Its result alone
does not certify the generated sampler: zero-mass fallback can introduce lanes
outside the original source support. -/
def _root_.RePPL.Choir.Dialect.Region.buildUnchecked :
    {context : Ctx} →
      {judgment : Judgment} →
      Phrase context judgment →
      Val (Dialect.Region.produces judgment :: context) (.real .nonneg) →
      Option (Dialect.Region.Built context (Dialect.Region.produces judgment))
  | _, _, .ret value, density => some (density.instantiate value, ch% pure value)
  | _, _, .score weight, density =>
      let returnedDensity := density.instantiate (ch% ())
      some (ch% weight * returnedDensity, ch% pure ())
  | _, _, .lift body, density => buildUnchecked (judgment := .code .prob _) body density
  | _, _, .prim .uniform arguments, density =>
      (Dialect.Region.ignored density).map fun outer => (outer, Phrase.prim .uniform arguments)
  | _, _, .bind (left := left) (first := first) source body, density =>
      match left, first, source, body with
      | _, _, .normalizeTotal region, continuation =>
          match Code.okTail? continuation with
          | none => none
          | some found =>
              ((buildUnchecked region (found.down.same ▸ density)).bind fun tilted =>
                  (buildUnchecked region Dialect.Region.one).map
                    (Dialect.Region.normalized tilted)).map
                fun built => found.down.same.symm ▸ built
      | _, first, source, body =>
          Dialect.Region.recognized (Phrase.bind source body) density fun _ =>
            (buildUnchecked body (density.rename (Renaming.lift (Renaming.weaken first)))).bind
              fun continued =>
                (buildUnchecked source continued.1).bind fun started =>
                  some (started.1, ch% do
                    let value ← started.2
                    continued.2)
  | _, _, .sumCases (left := left) (right := right) scrutinee first second, density =>
      (buildUnchecked first (density.rename (Renaming.lift (Renaming.weaken left)))).bind
        fun leftBuilt =>
          (buildUnchecked second (density.rename (Renaming.lift (Renaming.weaken right)))).bind
            fun rightBuilt =>
              let leftMass := leftBuilt.1
              let rightMass := rightBuilt.1
              let leftSampler := leftBuilt.2
              let rightSampler := rightBuilt.2
              some ((ch% match scrutinee with | inl left => leftMass | inr right => rightMass),
                (ch% match scrutinee with | inl left => leftSampler | inr right => rightSampler))
  | _, _, .superpose (.index [count]) body, density =>
      if nonzero : count = 0 then none
      else
        (buildUnchecked body
            (density.rename (Renaming.lift (Renaming.weaken (.index [count]))))).map
          (Dialect.Region.superposition count ⟨nonzero⟩)
  | _, _, .vmap values body, density =>
      (Dialect.Region.ignored density).bind fun outer =>
        (buildUnchecked body Dialect.Region.one).map (Dialect.Region.product values outer)
  | _, _, _, _ => none
termination_by structural _ _ phrase => phrase

/-- A supported region's mass and tilted sampler. Check the source and density
once, before recursive construction, so zero-mass fallback lanes contain only
supported code. A failed check is an explicit refusal of this fragment. -/
def _root_.RePPL.Choir.Dialect.Region.build {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment)
    (density : Val (Dialect.Region.produces judgment :: context) (.real .nonneg)) :
    Option (Dialect.Region.Built context (Dialect.Region.produces judgment)) :=
  if Dialect.Region.supported phrase && !Dialect.Region.suspends density then
    Dialect.Region.buildUnchecked phrase density
  else none

/-- A region's sampler: its law normalized wherever its mass is finite and
positive, or `none` when the region holds a suspension or leaves the fragment. -/
def _root_.RePPL.Choir.Dialect.Region.sample {context : Ctx} {result : Ty}
    (region : Code context .sfin result) : Option (Code context .prob result) :=
  (Dialect.Region.build region Dialect.Region.one).map Prod.snd

/-- A region's mass, the value its sampler's `normalize` divides by. -/
def _root_.RePPL.Choir.Dialect.Region.mass {context : Ctx} {result : Ty}
    (region : Code context .sfin result) : Option (Val context (.real .nonneg)) :=
  (Dialect.Region.build region Dialect.Region.one).map Prod.fst

/-! ### What building a program's regions spends

`build` does work the program's syntax does not show: it renames and
instantiates densities, a nested `normalizeOk` builds its body twice, and an
instantiated density copies its value at every occurrence. `cost` bounds that
work before anything is built, from footprints of the terms the builders would
touch, and `evaluations` bounds what the built sampler does at each call.
Neither bound is proved; the pins of `Tests.Choir.Law.Region` check `cost` against
an instrumented replay of `build`.
-/

/-- The most walker entries the builders of all a program's regions may make,
with the nodes of the samplers they return: the scale of the thunk inliner's
`Thunk.inlineNodes`. -/
def _root_.RePPL.Choir.Dialect.Region.regionWork : Nat := 2 ^ 16

/-- The most scalar evaluations a rewritten program, its regions' samplers
included, may make in one call. -/
def _root_.RePPL.Choir.Dialect.Region.regionEvaluations : Nat := 2 ^ 20

/-- A count saturated just past `cap`. Sums, products and maxima of saturated
counts saturate exactly as the counts do, so a count past `cap` stays past it.
Nothing subtracts a saturated count. -/
def _root_.RePPL.Choir.Dialect.Region.clip (cap value : Nat) : Nat := min value (cap + 1)

/-- A count saturated past `regionWork`. -/
abbrev _root_.RePPL.Choir.Dialect.Region.sat (value : Nat) : Nat :=
  Dialect.Region.clip Dialect.Region.regionWork value

/-- A variable's de Bruijn index. -/
def _root_.RePPL.Choir.Dialect.Region.index : {context : Ctx} → {ty : Ty} → Var context ty → Nat
  | _, _, .head => 0
  | _, _, .tail rest => index rest + 1

/-- Upper bounds on a phrase as the walkers see it. `nodes` counts its nodes.
The rest weigh its variable occurrences by depth: `bound` sums `r + 1` over
occurrences of variables bound `r` binders above them inside the phrase; `free`
sums `d + 2` over occurrences at depth `d` of free variables other than the
context's head; `head` sums `d + 2` over the head's occurrences; `heads` counts
them. -/
structure _root_.RePPL.Choir.Dialect.Region.Footprint where
  nodes : Nat
  bound : Nat := 0
  free : Nat := 0
  head : Nat := 0
  heads : Nat := 0

/-- Everything the accounting reads of a phrase's syntax, from one walk: its
nodes, and sums over its variable occurrences, an occurrence of index `i` at `d`
binders beneath the root adding `d + i + 2` to `spine`, `i + 1` to `indices`,
and its weights to `footprint`'s four. Bit `j` of `occurs` records that free
variable `j` of the root's context occurs. -/
structure _root_.RePPL.Choir.Dialect.Region.Summary where
  nodes : Nat := 1
  spine : Nat := 0
  indices : Nat := 0
  bound : Nat := 0
  free : Nat := 0
  head : Nat := 0
  heads : Nat := 0
  occurs : Nat := 0

namespace Summary

/-- An occurrence of index `index` at `depth` binders beneath the root. -/
def _root_.RePPL.Choir.Dialect.Region.Summary.occurrence (depth index : Nat) :
    Dialect.Region.Summary where
  spine := depth + index + 2
  indices := index + 1
  bound := if index < depth then index + 1 else 0
  free := if depth < index then depth + 2 else 0
  head := if index = depth then depth + 2 else 0
  heads := if index = depth then 1 else 0
  occurs := if depth ≤ index then 1 <<< (index - depth) else 0

/-- Two sibling subtrees. -/
def _root_.RePPL.Choir.Dialect.Region.Summary.add (left right : Dialect.Region.Summary) :
    Dialect.Region.Summary :=
  ⟨left.nodes + right.nodes, left.spine + right.spine, left.indices + right.indices,
    left.bound + right.bound, left.free + right.free, left.head + right.head,
    left.heads + right.heads, left.occurs ||| right.occurs⟩

/-- The node above the subtrees. -/
def _root_.RePPL.Choir.Dialect.Region.Summary.above (children : Dialect.Region.Summary) :
    Dialect.Region.Summary :=
  { children with nodes := children.nodes + 1 }

/-- The phrase's footprint, exactly. -/
def _root_.RePPL.Choir.Dialect.Region.Summary.footprint (summary : Dialect.Region.Summary) :
    Dialect.Region.Footprint :=
  ⟨summary.nodes, summary.bound, summary.free, summary.head, summary.heads⟩

/-- One source observation, including the variable spine and the binder/role
lookup layers. A one-node free variable can have an arbitrarily large index. -/
def _root_.RePPL.Choir.Dialect.Region.Summary.observation (summary : Dialect.Region.Summary) :
    Nat :=
  summary.nodes + summary.spine

/-- What reading the footprint observes: the size once and four occurrence
walks, each of which also reads the variable's complete index spine. -/
def _root_.RePPL.Choir.Dialect.Region.Summary.footprintObservations
    (summary : Dialect.Region.Summary) : Nat :=
  5 * summary.nodes + 4 * summary.indices

end Summary

/-- A phrase's summary, its occurrences counted from `depth` binders down. -/
def _root_.RePPL.Choir.Dialect.Region.summarize :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Nat → Dialect.Region.Summary
  | _, _, .var v, depth => .occurrence depth (Dialect.Region.index v)
  | _, _, .atomEq left right, depth
  | _, _, .indexEq left right, depth
  | _, _, .indexArith _ left right, depth
  | _, _, .pair left right, depth
  | _, _, .app left right, depth
  | _, _, .binary _ left right, depth
  | _, _, .tensorIndex left right, depth
  | _, _, .dotGeneral _ _ _ left right, depth
  | _, _, .argsCons left right, depth
  | _, _, .fold left right _, depth => ((summarize left depth).add (summarize right depth)).above
  | _, _, .projectFirst child, depth
  | _, _, .projectSecond child, depth
  | _, _, .inl child, depth
  | _, _, .inr child, depth
  | _, _, .unary _ child, depth
  | _, _, .reduce _ _ child, depth
  | _, _, .ret child, depth
  | _, _, .prim _ child, depth
  | _, _, .lift child, depth
  | _, _, .score child, depth
  | _, _, .normalizeTotal child, depth
  | _, _, .promote child, depth
  | _, _, .thunk child, depth
  | _, _, .force child, depth
  | _, _, .roll child, depth
  | _, _, .unroll child _, depth => (summarize child depth).above
  | _, _, .lam body, depth
  | _, _, .tabulate body, depth
  | _, _, .superpose _ body, depth
  | _, _, .mem _ body, depth => (summarize body (depth + 1)).above
  | _, _, .memRec _ _ _ body, depth => ((summarize body (depth + 2)).above).above
  | _, _, .valueSumCases scrutinee left right, depth
  | _, _, .sumCases scrutinee left right, depth =>
      (((summarize scrutinee depth).add (summarize left (depth + 1))).add
        (summarize right (depth + 1))).above
  | _, _, .ite condition left right, depth
  | _, _, .scatterAdd _ condition left right, depth =>
      (((summarize condition depth).add (summarize left depth)).add (summarize right depth)).above
  | _, _, .fix initial body, depth =>
      ((summarize initial depth).add (summarize body (depth + 2))).above
  | _, _, .rankFix _ _ initial body, depth =>
      ((summarize initial depth).add (summarize body (depth + 2))).above
  | _, _, .foldM initial step rows, depth =>
      (((summarize initial depth).add (summarize step (depth + 2))).add (summarize rows depth)).above
  | _, _, .bind first body, depth
  | _, _, .vmap first body, depth =>
      ((summarize first depth).add (summarize body (depth + 1))).above
  | _, _, _, _ => {}
termination_by structural _ _ phrase => phrase

namespace Footprint

/-- A one-node constant, the density `one` among them. -/
def _root_.RePPL.Choir.Dialect.Region.Footprint.constant : Dialect.Region.Footprint :=
  { nodes := 1 }

/-- The head variable. -/
def _root_.RePPL.Choir.Dialect.Region.Footprint.headVar : Dialect.Region.Footprint :=
  { nodes := 1, head := 2, heads := 1 }

/-- Two phrases beneath one root, at the root's depth. -/
def _root_.RePPL.Choir.Dialect.Region.Footprint.join (left right : Dialect.Region.Footprint) :
    Dialect.Region.Footprint :=
  ⟨Dialect.Region.sat (left.nodes + right.nodes), Dialect.Region.sat (left.bound + right.bound),
    Dialect.Region.sat (left.free + right.free), Dialect.Region.sat (left.head + right.head),
    Dialect.Region.sat (left.heads + right.heads)⟩

/-- With `extra` nodes above the root that bind nothing. -/
def _root_.RePPL.Choir.Dialect.Region.Footprint.grow (extra : Nat)
    (phrase : Dialect.Region.Footprint) : Dialect.Region.Footprint :=
  { phrase with nodes := Dialect.Region.sat (phrase.nodes + extra) }

/-- The walker entries of a rename by `weaken` or `lift (weaken _)`, or of a
`dropHead?`: one per node, and at an occurrence at depth `d` at most `d + 2`
renamer layers. -/
def _root_.RePPL.Choir.Dialect.Region.Footprint.renamed (phrase : Dialect.Region.Footprint) : Nat :=
  Dialect.Region.sat (phrase.nodes + phrase.bound + phrase.free + phrase.head)

/-- With every free occurrence a possible head, weighing `pool` in all. -/
def _root_.RePPL.Choir.Dialect.Region.Footprint.exposed (phrase : Dialect.Region.Footprint)
    (pool : Nat) : Dialect.Region.Footprint :=
  { phrase with free := pool, head := pool, heads := pool }

/-- Weakened: the head joins the other free variables. -/
def _root_.RePPL.Choir.Dialect.Region.Footprint.weakened (phrase : Dialect.Region.Footprint) :
    Dialect.Region.Footprint :=
  { phrase with free := Dialect.Region.sat (phrase.free + phrase.head), head := 0, heads := 0 }

/-- With the head dropped by `dropHead?`: any free occurrence may be the new
head. -/
def _root_.RePPL.Choir.Dialect.Region.Footprint.dropped (phrase : Dialect.Region.Footprint) :
    Dialect.Region.Footprint :=
  phrase.exposed (Dialect.Region.sat (phrase.free + phrase.head))

/-- Beneath a new binder of its head: the head's occurrences become bound, and
each free occurrence sits one binder deeper, weighing `d + 3 ≤ 2 (d + 2)`. -/
def _root_.RePPL.Choir.Dialect.Region.Footprint.closed (phrase : Dialect.Region.Footprint) :
    Dialect.Region.Footprint :=
  let bound := Dialect.Region.sat (phrase.bound + phrase.head)
  ({ phrase with nodes := Dialect.Region.sat (phrase.nodes + 1), bound := bound }).exposed
    (Dialect.Region.sat (2 * phrase.free))

/-- `phrase.instantiate value`: a copy of the value at each head occurrence,
whose free occurrences then sit as deep as that occurrence, weighing at most
the product of the two weights. -/
def _root_.RePPL.Choir.Dialect.Region.Footprint.instantiated
    (phrase value : Dialect.Region.Footprint) : Dialect.Region.Footprint :=
  ({ nodes := Dialect.Region.sat (phrase.nodes + phrase.heads * value.nodes),
     bound := Dialect.Region.sat (phrase.bound + phrase.heads * value.bound) } :
      Dialect.Region.Footprint).exposed
    (Dialect.Region.sat (phrase.free + phrase.head * (value.free + value.head)))

/-- The walker entries of `phrase.instantiate value`. A head occurrence at depth
`d` crosses `d + 1` lifted layers and weakens the value at `d` of them; any
other occurrence crosses at most its depth's layers, weakening a one-node
variable at each. -/
def _root_.RePPL.Choir.Dialect.Region.Footprint.instantiating
    (phrase value : Dialect.Region.Footprint) : Nat :=
  Dialect.Region.sat
    (phrase.nodes + 3 * phrase.bound + 3 * phrase.free + phrase.head * (1 + value.renamed))

end Footprint

/-- What building a region spends: the walker entries `build` makes, and bounds
on the mass's footprint and the sampler's nodes. -/
structure _root_.RePPL.Choir.Dialect.Region.Cost where
  work : Nat
  mass : Dialect.Region.Footprint
  sampler : Nat

/-- The tilted tensor binds the effective weights and renames the density
under that binder. Its head becomes bound by the lane, and older variables
move two binders deeper, still within `closed`'s factor of two since
`d + 4 ≤ 2 (d + 2)`. The row lookup has three nodes and bound weight
`2 + 1`. The quotient weakens its numerator. -/
def _root_.RePPL.Choir.Dialect.Region.categoricalCost
    (weights density : Dialect.Region.Footprint) : Dialect.Region.Cost :=
  let effective := (weights.join weights).grow 6
  let entry : Dialect.Region.Footprint := { nodes := 3, bound := 3 }
  let tilt := ((entry.join density.closed).join effective).grow 3
  let denominator := effective.grow 3
  let positiveArm := (((tilt.grow 1).weakened.grow 1).join .headVar).grow 2
  { work := Dialect.Region.sat
      (density.renamed + (tilt.grow 1).renamed +
        Dialect.Region.drawOverhead + 64)
    mass :=
      (denominator.join (Dialect.Region.Footprint.constant.closed.join positiveArm.closed)).grow 1
    sampler := Dialect.Region.sat (tilt.nodes + Dialect.Region.drawOverhead) }

/-- What `build` spends on a region at a density, with the original-syntax
observations that reckoning makes, following its footprint reads. Density
algebra operates on metadata, not syntax. -/
structure _root_.RePPL.Choir.Dialect.Region.Construction where
  cost : Dialect.Region.Cost
  observations : Nat

def _root_.RePPL.Choir.Dialect.Region.calledConstruction {context : Ctx} {count : Nat}
    (weights : Val context (.tensor [count] (.real .nonneg))) (density : Dialect.Region.Footprint)
    (read : Nat) : Dialect.Region.Construction :=
  let summary := Dialect.Region.summarize weights 0
  let cost := Dialect.Region.categoricalCost summary.footprint density
  ⟨{ cost with work := Dialect.Region.sat (read + cost.work + 1) },
    read + summary.footprintObservations + 1⟩

/-- What `build` spends on a region at a density of footprint `density`, arm
for arm, and what reckoning it observes. A bind follows the same view as
`recognized`, and a nested normalizer charges its body's cost
twice: the cost is monotone in the density, and the density one is the least
footprint. The observations do not depend on the density. -/
def _root_.RePPL.Choir.Dialect.Region.construction :
    {context : Ctx} →
      {judgment : Judgment} →
      Phrase context judgment →
      Dialect.Region.Footprint →
      Dialect.Region.Construction
  | _, _, .ret value, density =>
      let summary := Dialect.Region.summarize value 0
      ⟨⟨Dialect.Region.sat (density.instantiating summary.footprint + 2),
          density.instantiated summary.footprint, Dialect.Region.sat (summary.nodes + 1)⟩,
        1 + 3 * summary.footprintObservations⟩
  | _, _, .score weight, density =>
      let summary := Dialect.Region.summarize weight 0
      ⟨⟨Dialect.Region.sat (density.instantiating .constant + 4),
          (summary.footprint.join (density.instantiated .constant)).grow 1, 2⟩,
        1 + summary.footprintObservations⟩
  | _, _, .lift body, density =>
      let built := construction body density
      ⟨{ built.cost with work := Dialect.Region.sat (built.cost.work + 1) }, 1 + built.observations⟩
  | _, _, .prim .uniform argument, density =>
      let summary := Dialect.Region.summarize argument 0
      ⟨⟨Dialect.Region.sat (density.renamed + density.nodes + 2), density.dropped,
          Dialect.Region.sat (summary.nodes + 1)⟩,
        1 + summary.footprintObservations⟩
  | _, _, .bind (left := left) (first := first) source body, density =>
      match left, first, source, body with
      | _, _, .normalizeTotal region, _ =>
          let built := construction region density
          let positiveArm := ((built.cost.mass.weakened.grow 1).join .headVar).grow 2
          ⟨⟨Dialect.Region.sat (2 * built.cost.work + built.cost.mass.renamed + 16),
              ((built.cost.mass.grow 2).join
                  (Dialect.Region.Footprint.constant.closed.join positiveArm.closed)).grow
                1,
              built.cost.sampler⟩,
            1 + built.observations⟩
      | _, _, source, body =>
          let (read, call) := Dialect.Region.readCall (Phrase.bind source body)
          match call with
          | some (.inl direct) => Dialect.Region.calledConstruction direct.weights density read
          | some (.inr lifted) => Dialect.Region.calledConstruction lifted.weights density read
          | none =>
              let continued := construction body density
              let started := construction source continued.cost.mass
              ⟨⟨Dialect.Region.sat (density.renamed + continued.cost.work +
                    started.cost.work + read + 1),
                  started.cost.mass,
                  Dialect.Region.sat (started.cost.sampler + continued.cost.sampler + 1)⟩,
                read + 1 + continued.observations + started.observations⟩
  | _, _, .sumCases scrutinee left right, density =>
      let summary := Dialect.Region.summarize scrutinee 0
      let leftBuilt := construction left density
      let rightBuilt := construction right density
      ⟨⟨Dialect.Region.sat (2 * density.renamed + leftBuilt.cost.work + rightBuilt.cost.work + 3),
          (summary.footprint.join
              (leftBuilt.cost.mass.closed.join rightBuilt.cost.mass.closed)).grow
            1,
          Dialect.Region.sat
            (summary.nodes + leftBuilt.cost.sampler + rightBuilt.cost.sampler + 1)⟩,
        1 + 2 * summary.footprintObservations + leftBuilt.observations + rightBuilt.observations⟩
  | _, _, .superpose (.index [_]) body, density =>
      let built := construction body density
      ⟨⟨Dialect.Region.sat (density.renamed + built.cost.work + Dialect.Region.drawOverhead + 8),
          built.cost.mass.closed.grow 1,
          Dialect.Region.sat
            (built.cost.mass.closed.nodes + built.cost.sampler + Dialect.Region.drawOverhead + 2)⟩,
        1 + built.observations⟩
  | _, _, .vmap values body, density =>
      let built := construction body .constant
      let summary := Dialect.Region.summarize values 0
      let entry := (summary.footprint.weakened.join .headVar).grow 1
      ⟨⟨Dialect.Region.sat (density.renamed +
            density.nodes +
            built.cost.work +
            built.cost.mass.renamed +
            summary.footprint.renamed +
            built.cost.mass.instantiating entry +
            8),
          (density.dropped.join (built.cost.mass.instantiated entry).closed).grow 2,
          Dialect.Region.sat (summary.nodes + built.cost.sampler + 1)⟩,
        1 + 3 * summary.footprintObservations + built.observations⟩
  | _, _, _, _ => ⟨⟨1, .constant, 0⟩, 1⟩
termination_by structural _ _ phrase => phrase

/-- Regional construction and copy work. Original-source admission and the
bounded spine observations have a separate `baselineBound`; they do not spend
the sampler-construction quota. -/
def _root_.RePPL.Choir.Dialect.Region.cost {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (density : Dialect.Region.Footprint) : Dialect.Region.Cost :=
  (Dialect.Region.construction phrase density).cost

/-- One source observation of a phrase, `Summary.observation`. -/
def _root_.RePPL.Choir.Dialect.Region.observationWork {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Nat :=
  (Dialect.Region.summarize phrase 0).observation

/-- Original-syntax observations made by reckoning a region's cost. -/
def _root_.RePPL.Choir.Dialect.Region.constructionObservations {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Nat :=
  (Dialect.Region.construction phrase .constant).observations

/-- A region's original role/admission observations and its metadata pass.
The other two original-source walks cover the shared sampler's plainness and
final evaluation accounting. Newly generated copies are charged separately. -/
def _root_.RePPL.Choir.Dialect.Region.regionObservations {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Nat :=
  Dialect.Region.constructionObservations phrase + 4 * Dialect.Region.observationWork phrase

/-- The original spine is visited once. A known branch selects a subterm;
unknown ordinary cases have disjoint original arms. A normalizer's second
copy of its continuation is marked generated and consumes regional work. -/
def _root_.RePPL.Choir.Dialect.Region.baselineBound :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Nat
  | _, _, .bind (.normalizeTotal region) body =>
      1 + Dialect.Region.regionObservations region + baselineBound body
  | _, _, .bind source body => 1 + baselineBound source + baselineBound body
  | _, _, .sumCases scrutinee left right =>
      1 + 2 * Dialect.Region.observationWork scrutinee + baselineBound left + baselineBound right
  | _, _, .vmap values body => 1 + 2 * Dialect.Region.observationWork values + baselineBound body
  | _, _, .lift body => 1 + baselineBound body
  | _, _, .promote body => 1 + baselineBound body
  | _, _, .force (.var boundVar) =>
      3 * Dialect.Region.observationWork (Phrase.force (Phrase.var boundVar))
  | _, _, phrase => 1 + 2 * Dialect.Region.observationWork phrase
termination_by structural _ _ phrase => phrase

/-- Whether a type holds a function or a suspension anywhere. A declaration
counts as holding one: its fields are not read here, so its bound stays
`unbounded`. -/
def _root_.RePPL.Choir.Dialect.Region.callable : Ty → Bool
  | .arrow _ _ => true
  | .thunk _ _ => true
  | .product left right => callable left || callable right
  | .sum left right => callable left || callable right
  | .tensor _ element => callable element
  | .data _ _ _ => true
  | .unit | .bool | .atom | .nat | .real _ | .index _ => false

/-- The entries of a shape, saturated past `regionEvaluations`. -/
def _root_.RePPL.Choir.Dialect.Region.extent (shape : Shape) : Nat :=
  Dialect.Region.clip Dialect.Region.regionEvaluations (shape.foldr (· * ·) 1)

/-- Past `regionEvaluations`: a phrase whose evaluations one walk cannot bound. -/
def _root_.RePPL.Choir.Dialect.Region.unbounded : Nat := Dialect.Region.regionEvaluations + 1

/-- Whether a type holds a list anywhere. A declaration counts as one, since no
type bounds the size of its trees either. -/
def _root_.RePPL.Choir.Dialect.Region.listed : Ty → Bool
  | .product left right | .sum left right => listed left || listed right
  | .tensor _ element => listed element
  | .data _ _ _ => true
  | .unit | .bool | .atom | .nat | .real _ | .index _ | .arrow _ _ | .thunk _ _ => false

/-- The words a value of this type crosses in, at least one, by the lane rule
of `Ty.lanes`, saturated past `regionEvaluations`. A list's words depend on its
length, which no type bounds, so a type that holds one, or a declaration, is
`unbounded`. -/
def _root_.RePPL.Choir.Dialect.Region.scalars (ty : Ty) : Nat :=
  if Dialect.Region.listed ty then Dialect.Region.unbounded
  else Dialect.Region.clip Dialect.Region.regionEvaluations (Nat.max 1 ty.lanes)

/-- The words a phrase's value takes: its node writes them at most once a run,
whether it builds the value, copies it into a pair, a map's entry or a case's
result, or returns it. -/
def _root_.RePPL.Choir.Dialect.Region.written {context : Ctx} {judgment : Judgment}
    (_ : Phrase context judgment) : Nat :=
  Dialect.Region.scalars (Dialect.Region.produces judgment)

def _root_.RePPL.Choir.Dialect.Region.positionFold? {context : Ctx} {left right : Judgment}
    (algebra : Phrase context left) (tree : Phrase context right) : Option (Shape × Ty) :=
  match algebra, tree with
  | .lam (argument := layer) _, .nullary (.positions shape) => some (shape, layer)
  | _, _ => none

/-- A bound on the scalar evaluations one run of a phrase makes below its root,
saturated past `regionEvaluations`: each child counts the words of its value
and its own evaluations, and `runs` adds the root's words. Both arms of every
choice count; a map or a table counts its body once per entry, and once at
extent zero. A first-order fold of the positions of a known shape counts the
algebra, index, input layer and result at every step, including the empty
layer. A categorical is charged as written, including this fold, even if the
lowering fuses it. The bound is `unbounded` at other folds, at values holding
lists, at binders holding functions, at thunks and forces, at `mem` and at
`recur`. With no function bound to a variable, nothing shares a function: an
application may return one, but each `lam` runs at most once for each run of
the expression that holds it, so its body counts once per occurrence. -/
def _root_.RePPL.Choir.Dialect.Region.evaluations :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Nat
  | _, _, .atomEq left right
  | _, _, .indexEq left right
  | _, _, .indexArith _ left right
  | _, _, .pair left right
  | _, _, .app left right
  | _, _, .binary _ left right
  | _, _, .tensorIndex left right
  | _, _, .dotGeneral _ _ _ left right
  | _, _, .argsCons left right =>
      Dialect.Region.clip Dialect.Region.regionEvaluations
        (Dialect.Region.written left +
          evaluations left +
          Dialect.Region.written right +
          evaluations right)
  | _, _, .projectFirst child
  | _, _, .projectSecond child
  | _, _, .inl child
  | _, _, .inr child
  | _, _, .unary _ child
  | _, _, .ret child
  | _, _, .lift child
  | _, _, .score child
  | _, _, .promote child
  | _, _, .roll child
  | _, _, .unroll child _ =>
      Dialect.Region.clip Dialect.Region.regionEvaluations
        (Dialect.Region.written child + evaluations child)
  | _, _, .valueSumCases (left := left) (right := right) scrutinee first second
  | _, _, .sumCases (left := left) (right := right) scrutinee first second =>
      if Dialect.Region.callable left || Dialect.Region.callable right then Dialect.Region.unbounded
      else
        Dialect.Region.clip Dialect.Region.regionEvaluations
          (Dialect.Region.written scrutinee +
            evaluations scrutinee +
            Dialect.Region.written first +
            evaluations first +
            Dialect.Region.written second +
            evaluations second)
  | _, _, .ite condition first second
  | _, _, .scatterAdd _ condition first second =>
      Dialect.Region.clip Dialect.Region.regionEvaluations
        (Dialect.Region.written condition +
          evaluations condition +
          Dialect.Region.written first +
          evaluations first +
          Dialect.Region.written second +
          evaluations second)
  | _, _, .lam (argument := argument) body
  | _, _, .superpose (index := argument) _ body =>
      if Dialect.Region.callable argument then Dialect.Region.unbounded
      else
        Dialect.Region.clip Dialect.Region.regionEvaluations
          (Dialect.Region.written body + evaluations body)
  | _, _, .reduce (shape := shape) _ _ child =>
      Dialect.Region.clip Dialect.Region.regionEvaluations
        (Dialect.Region.written child + evaluations child + Dialect.Region.extent shape)
  | _, _, .tabulate (shape := shape) body =>
      Dialect.Region.clip Dialect.Region.regionEvaluations
        (Nat.max 1 (Dialect.Region.extent shape) * (Dialect.Region.written body + evaluations body))
  | _, _, .vmap (shape := shape) (argument := argument) values body =>
      if Dialect.Region.callable argument then Dialect.Region.unbounded
      else
        Dialect.Region.clip Dialect.Region.regionEvaluations
          (Dialect.Region.written values +
            evaluations values +
            Nat.max 1 (Dialect.Region.extent shape) *
              (Dialect.Region.written body + evaluations body))
  | _, _, .prim (.require (.positiveTotal shape)) arguments =>
      Dialect.Region.clip Dialect.Region.regionEvaluations
        (Dialect.Region.written arguments + evaluations arguments + Dialect.Region.extent shape)
  | _, _, .prim _ arguments =>
      Dialect.Region.clip Dialect.Region.regionEvaluations
        (Dialect.Region.written arguments + evaluations arguments)
  | _, _, .bind (first := first) source body =>
      if Dialect.Region.callable first then
        Dialect.Region.unbounded
      else
        Dialect.Region.clip Dialect.Region.regionEvaluations
          (Dialect.Region.written source +
            evaluations source +
            Dialect.Region.written body +
            evaluations body)
  | context, _, .fold (result := result) algebra tree _ =>
      match Dialect.Region.positionFold? algebra tree with
      | none => Dialect.Region.unbounded
      | some (shape, layer) =>
          if Dialect.Region.callable result || context.any Dialect.Region.callable then
            Dialect.Region.unbounded
          else
            Dialect.Region.clip Dialect.Region.regionEvaluations
              ((Dialect.Region.extent shape + 1) *
                (Dialect.Region.written algebra + evaluations algebra +
                  Dialect.Region.scalars (.index shape) + Dialect.Region.scalars layer +
                  Dialect.Region.scalars result))
  | _, _, .mem _ _
  | _, _, .memRec _ _ _ _
  | _, _, .thunk _
  | _, _, .force _
  | _, _, .fix _ _
  | _, _, .rankFix _ _ _ _
  | _, _, .foldM _ _ _
  | _, _, .normalizeTotal _ => Dialect.Region.unbounded
  | _, _, _ => 0
termination_by structural _ _ phrase => phrase

/-- The words a function's final result takes, through every curried arrow. -/
def _root_.RePPL.Choir.Dialect.Region.answered : Ty → Nat
  | .arrow _ result => answered result
  | ty => Dialect.Region.scalars ty

/-- The words the native call writes out past a phrase's own value: a program
that returns a function is applied to its argument once, and the result is
exported. Any other value is exported as it is. -/
def _root_.RePPL.Choir.Dialect.Region.exported : Ty → Nat
  | .arrow _ result => Dialect.Region.answered result
  | .unit | .bool | .atom | .nat | .real _ | .index _ | .product _ _ | .sum _ _ | .tensor _ _ | .thunk _ _
  | .data _ _ _ => 0

/-- `evaluations` with the words of the phrase's own value and of what the call
exports: what one run of the whole phrase makes. -/
def _root_.RePPL.Choir.Dialect.Region.runs {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Nat :=
  Dialect.Region.clip Dialect.Region.regionEvaluations
    (Dialect.Region.written phrase +
      Dialect.Region.exported (Dialect.Region.produces judgment) +
      Dialect.Region.evaluations phrase)

/-! ### Rewriting a program's regions -/

/-- Structural evidence of a rewrite, before imposing its work budget and
protected-tag discipline. The normalizer arm records the one built sampler
shared by its zero and positive continuations. -/
inductive _root_.RePPL.Choir.Dialect.Region.RewriteTrace : {context : Ctx} → {judgment : Judgment} →
    Phrase context judgment → Phrase context judgment → Prop where
  | unchanged {source target : Ctx} {judgment : Judgment}
      (phrase : Phrase source judgment) (substitution : Substitution source target) :
      RewriteTrace (phrase.subst substitution) (phrase.subst substitution)
  | force {source target : Ctx} {grade : Grade} {result : Ty}
      (boundVar : Var source (.thunk grade result))
      (substitution : Substitution source target) (sampler : Code target grade result) :
      substitution boundVar = .thunk sampler →
      RewriteTrace (.force (substitution boundVar)) sampler
  | bind {source target : Ctx} {first result : Ty} {left right : Grade}
      {initial : Code source left first} {body : Code (first :: source) right result}
      {substitution : Substitution source target}
      {newInitial : Code target left first} {newBody : Code (first :: target) right result} :
      RewriteTrace (initial.subst substitution) newInitial →
      RewriteTrace (body.subst substitution.lift) newBody →
      RewriteTrace ((Phrase.bind initial body).subst substitution) (.bind newInitial newBody)
  | left {source target : Ctx} {left right result : Ty} {grade : Grade}
      {scrutinee : Val source (.sum left right)}
      {first : Code (left :: source) grade result} {second : Code (right :: source) grade result}
      {substitution : Substitution source target} {value : Val target left}
      {rewritten : Code target grade result} :
      scrutinee.subst substitution = .inl value →
      RewriteTrace (first.subst (Substitution.push substitution value)) rewritten →
      RewriteTrace ((Phrase.sumCases scrutinee first second).subst substitution) rewritten
  | right {source target : Ctx} {left right result : Ty} {grade : Grade}
      {scrutinee : Val source (.sum left right)}
      {first : Code (left :: source) grade result} {second : Code (right :: source) grade result}
      {substitution : Substitution source target} {value : Val target right}
      {rewritten : Code target grade result} :
      scrutinee.subst substitution = .inr value →
      RewriteTrace (second.subst (Substitution.push substitution value)) rewritten →
      RewriteTrace ((Phrase.sumCases scrutinee first second).subst substitution) rewritten
  | cases {source target : Ctx} {left right result : Ty} {grade : Grade}
      {scrutinee : Val source (.sum left right)}
      {first : Code (left :: source) grade result} {second : Code (right :: source) grade result}
      {newFirst : Code (left :: target) grade result} {newSecond : Code (right :: target) grade result}
      {substitution : Substitution source target} :
      RewriteTrace (first.subst substitution.lift) newFirst →
      RewriteTrace (second.subst substitution.lift) newSecond →
      RewriteTrace ((Phrase.sumCases scrutinee first second).subst substitution)
        (.sumCases (scrutinee.subst substitution) newFirst newSecond)
  | vmap {source target : Ctx} {shape : Shape} {argument result : Ty} {grade : Grade}
      {values : Val source (.tensor shape argument)} {body : Code (argument :: source) grade result}
      {newBody : Code (argument :: target) grade result}
      {substitution : Substitution source target} :
      RewriteTrace (body.subst substitution.lift) newBody →
      RewriteTrace ((Phrase.vmap values body).subst substitution) (.vmap (values.subst substitution) newBody)
  | lift {source target : Ctx} {result : Ty} {body : Code source .prob result}
      {newBody : Code target .prob result} {substitution : Substitution source target} :
      RewriteTrace (body.subst substitution) newBody →
      RewriteTrace ((Phrase.lift body).subst substitution) (.lift newBody)
  | promote {source target : Ctx} {result : Ty} {body : Code source .sfin result}
      {newBody : Code target .sfin result} {substitution : Substitution source target} :
      RewriteTrace (body.subst substitution) newBody →
      RewriteTrace ((Phrase.promote body).subst substitution) (.promote newBody)
  | normalize {source target : Ctx} {normalized result : Ty} {grade : Grade}
      {region : Code source .sfin normalized}
      {body : Code (Normalized normalized :: source) grade result}
      {substitution : Substitution source target}
      {weight : Val target (.real .nonneg)} {sampler : Code target .prob normalized}
      {zero : Code (.unit :: target) grade result}
      {positive : Code ((.real .positive) :: target) grade result} :
      Dialect.Region.build (region.subst substitution) Dialect.Region.one = some (weight, sampler) →
      RewriteTrace (body.subst
        (Substitution.push (substitution.rename (Renaming.weaken .unit)) (.inr (.inl .unit)))) zero →
      RewriteTrace (body.subst
        (Substitution.push (substitution.rename (Renaming.weaken (.real .positive)))
          (.inl (.thunk (sampler.weaken (.real .positive)))))) positive →
      RewriteTrace ((Phrase.bind (.normalizeTotal region) body).subst substitution)
        (.sumCases (.classify .positive (.widen (d := .nonneg) (e := .all) (by decide) weight)) zero positive)
  | normalizeZero {source target : Ctx} {normalized result : Ty} {grade : Grade}
      {region : Code source .sfin normalized}
      {body : Code (Normalized normalized :: source) grade result}
      {substitution : Substitution source target}
      {weight : Val target (.real .nonneg)} {sampler : Code target .prob normalized}
      {rewritten : Code target grade result} :
      Dialect.Region.build (region.subst substitution) Dialect.Region.one = some (weight, sampler) →
      weight = .rat .nonneg ⟨0, rfl⟩ →
      RewriteTrace (body.subst (Substitution.push substitution (.inr (.inl .unit)))) rewritten →
      RewriteTrace ((Phrase.bind (.normalizeTotal region) body).subst substitution) rewritten
  | normalizePositive {source target : Ctx} {normalized result : Ty} {grade : Grade}
      {region : Code source .sfin normalized}
      {body : Code (Normalized normalized :: source) grade result}
      {substitution : Substitution source target}
      {weight : Val target (.real .nonneg)} {sampler : Code target .prob normalized}
      {rational : RatIn .nonneg} {rewritten : Code target grade result} :
      Dialect.Region.build (region.subst substitution) Dialect.Region.one = some (weight, sampler) →
      weight = .rat .nonneg rational → rational ≠ ⟨0, rfl⟩ →
      RewriteTrace (body.subst (Substitution.push substitution (.inl (.thunk sampler)))) rewritten →
      RewriteTrace ((Phrase.bind (.normalizeTotal region) body).subst substitution) rewritten

/-- A refusal from the region pass, retained for native diagnostics. -/
inductive _root_.RePPL.Choir.Dialect.Region.Refusal where
  | escapingTag
  | unsupportedRegion
  | unsupportedSpine
  | constructionBudget
  | evaluationBudget
  deriving BEq, Repr, Inhabited, DecidableEq

def _root_.RePPL.Choir.Dialect.Region.Refusal.label : Dialect.Region.Refusal → String
  | .escapingTag => "normalizer tag or sampler thunk escapes its classifier"
  | .unsupportedRegion => "unsupported finite measure region"
  | .unsupportedSpine => "unsupported operation on the region spine"
  | .constructionBudget => "region construction exceeds its work bound"
  | .evaluationBudget => "rewritten region exceeds its evaluation bound"

/-- Variables introduced by the normalizer protocol may be read only by the
classifier, and its successful thunk only by a force. Ordinary variables are
unrestricted by this protocol. -/
inductive _root_.RePPL.Choir.Dialect.Region.Role where
  | ordinary
  | tag
  | failureTag
  | sampler
  deriving BEq, Repr, Inhabited

abbrev _root_.RePPL.Choir.Dialect.Region.Roles (context : Ctx) :=
  {ty : Ty} → Var context ty → Dialect.Region.Role

def _root_.RePPL.Choir.Dialect.Region.Roles.extend {context : Ctx} {bound : Ty}
    (role : Dialect.Region.Role) (roles : Dialect.Region.Roles context) :
    Dialect.Region.Roles (bound :: context)
  | _, .head => role
  | _, .tail boundVar => roles boundVar

def _root_.RePPL.Choir.Dialect.Region.Roles.ordinary {context : Ctx} :
    Dialect.Region.Roles context :=
  fun _ => .ordinary

/-- Whether every variable whose bit `occurs` sets is ordinary. -/
def _root_.RePPL.Choir.Dialect.Region.Roles.admits :
    {context : Ctx} → Dialect.Region.Roles context → Nat → Bool
  | [], _, _ => true
  | _ :: _, roles, occurs =>
      occurs == 0 ||
        ((occurs % 2 == 0 || roles .head == .ordinary) &&
          Dialect.Region.Roles.admits (fun boundVar => roles boundVar.tail) (occurs / 2))

/-- Test the source before substitution, so a literal zero tag cannot hide an
escaping protocol variable. The source's summary records every free variable
that occurs, and each must be ordinary. -/
def _root_.RePPL.Choir.Dialect.Region.roleFree {context : Ctx} (summary : Dialect.Region.Summary)
    (roles : Dialect.Region.Roles context) : Bool :=
  roles.admits summary.occurs

def _root_.RePPL.Choir.Dialect.Region.Role.payload :
    Dialect.Region.Role → Bool → Dialect.Region.Role
  | .tag, true => .sampler
  | .tag, false => .failureTag
  | _, _ => .ordinary

/-- Only zero and one have a classifier we can elide without consulting the
native literal encoder. Other rational masses may underflow or overflow. -/
inductive _root_.RePPL.Choir.Dialect.Region.LiteralMass {context : Ctx} (weight : Val context (.real .nonneg)) where
  | zero (literal : weight = .rat .nonneg ⟨0, rfl⟩)
  | one (literal : weight = .rat .nonneg ⟨1, rfl⟩)
  | unknown

def _root_.RePPL.Choir.Dialect.Region.literalMass {context : Ctx}
    (weight : Val context (.real .nonneg)) : Dialect.Region.LiteralMass weight :=
  match weight with
  | .rat .nonneg rational =>
      if zero : rational = ⟨0, rfl⟩ then .zero (by rw [zero])
      else if one : rational = ⟨1, rfl⟩ then .one (by rw [one])
      else .unknown
  | _ => .unknown

/-- Cached protocol images avoid constructing a tag just to inspect it again.
The value is materialized only at a genuinely substituting leaf. -/
inductive _root_.RePPL.Choir.Dialect.Region.KnownImage (context : Ctx) : Ty → Type where
  | unit : KnownImage context .unit
  | inl {left right : Ty} (value : KnownImage context left) : KnownImage context (.sum left right)
  | inr {left right : Ty} (value : KnownImage context right) : KnownImage context (.sum left right)
  | sampler {grade : Grade} {result : Ty} (code : Code context grade result) :
      KnownImage context (.thunk grade result)

def _root_.RePPL.Choir.Dialect.Region.KnownImage.value {context : Ctx} :
    {ty : Ty} → Dialect.Region.KnownImage context ty → Val context ty
  | _, .unit => ch% ()
  | _, .inl value => ch% inl value.value
  | _, .inr value => ch% inr value.value
  | _, .sampler code => ch% thunk code

def _root_.RePPL.Choir.Dialect.Region.KnownImage.extend {source target : Ctx} {bound : Ty}
    (value : Dialect.Region.KnownImage target bound) (substitution : Substitution source target) :
    Substitution (bound :: source) target :=
  substitution.push value.value

/-- The plan owns its substitution, so eliminating it never compares opaque
functions. The public certificate below relates it to the worker's map. -/
inductive _root_.RePPL.Choir.Dialect.Region.SubstitutionPlan : Ctx → Ctx → Type where
  | identity {context : Ctx} : SubstitutionPlan context context
  | general {source target : Ctx} (substitution : Substitution source target)
      (original : Bool) : SubstitutionPlan source target
  | extendKnown {source target : Ctx} {bound : Ty} (value : Dialect.Region.KnownImage target bound)
      (plan : SubstitutionPlan source target) : SubstitutionPlan (bound :: source) target

def _root_.RePPL.Choir.Dialect.Region.SubstitutionPlan.substitution {source target : Ctx} :
    Dialect.Region.SubstitutionPlan source target → Substitution source target
  | .identity => Substitution.id
  | .general substitution _ => substitution
  | .extendKnown value plan => value.extend plan.substitution

def _root_.RePPL.Choir.Dialect.Region.SubstitutionPlan.original {source target : Ctx} :
    Dialect.Region.SubstitutionPlan source target → Bool
  | .identity => true
  | .general _ original => original
  | .extendKnown _ plan => plan.original

def _root_.RePPL.Choir.Dialect.Region.SubstitutionPlan.identity? {source target : Ctx} :
    Dialect.Region.SubstitutionPlan source target → Bool
  | .identity => true
  | _ => false

def _root_.RePPL.Choir.Dialect.Region.SubstitutionPlan.image {source target : Ctx}
    (plan : Dialect.Region.SubstitutionPlan source target) {judgment : Judgment}
    (phrase : Phrase source judgment) :
    { image : Phrase target judgment // image = phrase.subst (@Dialect.Region.SubstitutionPlan.substitution source target plan) } :=
  match plan with
  | .identity => ⟨phrase, phrase.subst_id.symm⟩
  | other => ⟨phrase.subst (@Dialect.Region.SubstitutionPlan.substitution source target other), rfl⟩

def _root_.RePPL.Choir.Dialect.Region.SubstitutionPlan.lift {source target : Ctx} {bound : Ty} :
    Dialect.Region.SubstitutionPlan source target →
      Dialect.Region.SubstitutionPlan (bound :: source) (bound :: target)
  | .identity => .identity
  | plan =>
      .general
        (Substitution.lift (@Dialect.Region.SubstitutionPlan.substitution source target plan))
        plan.original

theorem _root_.RePPL.Choir.Dialect.Region.SubstitutionPlan.lift_substitution {source target : Ctx}
    {bound : Ty} (plan : Dialect.Region.SubstitutionPlan source target) :
    (@Dialect.Region.SubstitutionPlan.substitution (bound :: source) (bound :: target)
        (@Dialect.Region.SubstitutionPlan.lift source target bound plan)) =
      @Substitution.lift source target bound
        (@Dialect.Region.SubstitutionPlan.substitution source target plan) := by
  cases plan <;>
    simp only [Dialect.Region.SubstitutionPlan.lift, Dialect.Region.SubstitutionPlan.substitution,
      Substitution.lift_id]

def _root_.RePPL.Choir.Dialect.Region.SubstitutionPlan.known? {source target : Ctx}
    (plan : Dialect.Region.SubstitutionPlan source target) {ty : Ty} (boundVar : Var source ty) :
    Option
      { image : Dialect.Region.KnownImage target ty // image.value = plan.substitution boundVar } :=
  match plan, boundVar with
  | .extendKnown value _, .head => some ⟨value, rfl⟩
  | .extendKnown _ rest, .tail boundVar => rest.known? boundVar
  | _, _ => none

/-- Identity sharing carries its exact substitution equality. `original`
distinguishes the first source-spine visit from a generated duplicate. -/
structure _root_.RePPL.Choir.Dialect.Region.SubstitutionForm {source target : Ctx} (substitution : Substitution source target) where
  plan : Dialect.Region.SubstitutionPlan source target
  same : (@Dialect.Region.SubstitutionPlan.substitution source target plan) = @substitution

def _root_.RePPL.Choir.Dialect.Region.SubstitutionForm.identity {context : Ctx} :
    Dialect.Region.SubstitutionForm (Substitution.id (context := context)) :=
  ⟨.identity, rfl⟩

def _root_.RePPL.Choir.Dialect.Region.SubstitutionForm.general {source target : Ctx}
    {substitution : Substitution source target} (original : Bool := false) :
    Dialect.Region.SubstitutionForm substitution :=
  ⟨.general substitution original, rfl⟩

def _root_.RePPL.Choir.Dialect.Region.SubstitutionForm.extendKnown {source target : Ctx}
    {bound : Ty} {substitution : Substitution source target}
    (value : Dialect.Region.KnownImage target bound)
    (form : Dialect.Region.SubstitutionForm substitution) :
    Dialect.Region.SubstitutionForm (value.extend substitution) :=
  ⟨.extendKnown value form.plan,
    by simp only [Dialect.Region.SubstitutionPlan.substitution, form.same]⟩

def _root_.RePPL.Choir.Dialect.Region.SubstitutionForm.original {source target : Ctx}
    {substitution : Substitution source target}
    (form : Dialect.Region.SubstitutionForm substitution) : Bool :=
  form.plan.original

def _root_.RePPL.Choir.Dialect.Region.SubstitutionForm.identity? {source target : Ctx}
    {substitution : Substitution source target}
    (form : Dialect.Region.SubstitutionForm substitution) : Bool :=
  form.plan.identity?

def _root_.RePPL.Choir.Dialect.Region.SubstitutionForm.image {source target : Ctx}
    {substitution : Substitution source target}
    (form : Dialect.Region.SubstitutionForm substitution) {judgment : Judgment}
    (phrase : Phrase source judgment) :
    { image : Phrase target judgment // image = phrase.subst substitution } :=
  ⟨(form.plan.image phrase).val,
    (form.plan.image phrase).property.trans
      (congrArg (fun mapping : Substitution source target => phrase.subst mapping) form.same)⟩

def _root_.RePPL.Choir.Dialect.Region.SubstitutionForm.lift {source target : Ctx}
    {substitution : Substitution source target} {bound : Ty}
    (form : Dialect.Region.SubstitutionForm substitution) :
    Dialect.Region.SubstitutionForm (@Substitution.lift source target bound substitution) :=
  ⟨form.plan.lift, by rw [Dialect.Region.SubstitutionPlan.lift_substitution, form.same]⟩

def _root_.RePPL.Choir.Dialect.Region.SubstitutionForm.known? {source target : Ctx}
    {substitution : Substitution source target}
    (form : Dialect.Region.SubstitutionForm substitution) {ty : Ty} (boundVar : Var source ty) :
    Option { image : Dialect.Region.KnownImage target ty // image.value = substitution boundVar } :=
  (form.plan.known? boundVar).map fun image =>
    ⟨image.val,
      image.property.trans
        (congrArg (fun mapping : Substitution source target => mapping boundVar) form.same)⟩

inductive _root_.RePPL.Choir.Dialect.Region.SumImage {source target : Ctx} {left right : Ty}
    (scrutinee : Val source (.sum left right)) (substitution : Substitution source target) where
  | left (value : Dialect.Region.KnownImage target left) (image : scrutinee.subst substitution = .inl value.value)
  | right (value : Dialect.Region.KnownImage target right) (image : scrutinee.subst substitution = .inr value.value)
  | unknown

def _root_.RePPL.Choir.Dialect.Region.SubstitutionForm.sumImage {source target : Ctx}
    {substitution : Substitution source target}
    (form : Dialect.Region.SubstitutionForm substitution) {left right : Ty}
    (scrutinee : Val source (.sum left right)) : Dialect.Region.SumImage scrutinee substitution :=
  match scrutinee with
  | .var boundVar =>
      match form.known? boundVar with
      | some ⟨.inl value, same⟩ => .left value same.symm
      | some ⟨.inr value, same⟩ => .right value same.symm
      | _ => .unknown
  | _ => .unknown

/-- One capacity reservation per introduced sampler. Every further emitted
occurrence spends that sampler's capacity again, including generated branches. -/
abbrev _root_.RePPL.Choir.Dialect.Region.SamplerRefs (context : Ctx) :=
  {ty : Ty} → Var context ty → Option (Nat × Nat)

def _root_.RePPL.Choir.Dialect.Region.SamplerRefs.empty {context : Ctx} :
    Dialect.Region.SamplerRefs context :=
  fun _ => none

def _root_.RePPL.Choir.Dialect.Region.SamplerRefs.extend {context : Ctx} {bound : Ty}
    (reference : Option (Nat × Nat)) (references : Dialect.Region.SamplerRefs context) :
    Dialect.Region.SamplerRefs (bound :: context)
  | _, .head => reference
  | _, .tail boundVar => references boundVar

def _root_.RePPL.Choir.Dialect.Region.SamplerRefs.lift {context : Ctx} {bound : Ty}
    (references : Dialect.Region.SamplerRefs context) :
    Dialect.Region.SamplerRefs (bound :: context) :=
  references.extend none

structure _root_.RePPL.Choir.Dialect.Region.WorkState where
  remaining : Nat := Dialect.Region.regionWork
  observed : Nat := 0
  baselineLimit : Nat := 0
  used : Array Bool := #[]

def _root_.RePPL.Choir.Dialect.Region.WorkState.initial {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Dialect.Region.WorkState :=
  { baselineLimit := Dialect.Region.baselineBound phrase }

/-- The sampler quota is distinct from bounded original-source observations.
The latter include de Bruijn lookup layers; repeated/generated walks spend the
quota instead of being relabelled original-source work. -/
abbrev _root_.RePPL.Choir.Dialect.Region.RewriteM :=
  StateT Dialect.Region.WorkState (Except Dialect.Region.Refusal)

def _root_.RePPL.Choir.Dialect.Region.weakenedImages {context : Ctx}
    (images : Lower.Thunk.Images context) : Lower.Thunk.Images context :=
  fun boundVar => ((images boundVar).1, (images boundVar).2 + 1)

def _root_.RePPL.Choir.Dialect.Region.charge (work : Nat) : Dialect.Region.RewriteM Unit := do
  let state ← get
  if work ≤ state.remaining then set { state with remaining := state.remaining - work }
  else throw .constructionBudget

def _root_.RePPL.Choir.Dialect.Region.observeWork {source target : Ctx}
    {substitution : Substitution source target} (work : Nat)
    (form : Dialect.Region.SubstitutionForm substitution) : Dialect.Region.RewriteM Unit := do
  if form.original then
    let state ← get
    if state.observed + work ≤ state.baselineLimit then
      set { state with observed := state.observed + work }
    else throw .constructionBudget
  else Dialect.Region.charge work

def _root_.RePPL.Choir.Dialect.Region.observe {source target : Ctx}
    {substitution : Substitution source target} {judgment : Judgment}
    (phrase : Phrase source judgment) (form : Dialect.Region.SubstitutionForm substitution)
    (passes : Nat := 1) : Dialect.Region.RewriteM Unit :=
  Dialect.Region.observeWork (passes * Dialect.Region.observationWork phrase) form

def _root_.RePPL.Choir.Dialect.Region.visit {source target : Ctx}
    {substitution : Substitution source target}
    (form : Dialect.Region.SubstitutionForm substitution) : Dialect.Region.RewriteM Unit := do
  if form.original then
    let state ← get
    if state.observed < state.baselineLimit then set { state with observed := state.observed + 1 }
    else throw .constructionBudget
  else Dialect.Region.charge 1

def _root_.RePPL.Choir.Dialect.Region.reserveSampler (nodes : Nat) :
    Dialect.Region.RewriteM Nat := do
  Dialect.Region.charge nodes
  let state ← get
  if state.used.size < Dialect.Region.regionWork then
    set { state with used := state.used.push false }
    return state.used.size
  else throw .constructionBudget

def _root_.RePPL.Choir.Dialect.Region.useSampler (reference : Option (Nat × Nat)) :
    Dialect.Region.RewriteM Unit := do
  let some (slot, nodes) := reference | throw .escapingTag
  let state ← get
  if known : slot < state.used.size then
    if state.used[slot] then Dialect.Region.charge nodes
    else set { state with used := state.used.set slot true }
  else throw .escapingTag

def _root_.RePPL.Choir.Dialect.Region.plainImage {source target : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) (substitution : Substitution source target)
    (roles : Dialect.Region.Roles source) (images : Lower.Thunk.Images source)
    (form : Dialect.Region.SubstitutionForm substitution) :
    Dialect.Region.RewriteM
      { image : Phrase target judgment // image = phrase.subst substitution } := do
  let summary := Dialect.Region.summarize phrase 0
  Dialect.Region.observeWork (2 * summary.observation) form
  unless Dialect.Region.roleFree summary roles do throw .escapingTag
  unless form.identity? do
    Dialect.Region.charge (summary.nodes + Lower.Thunk.substWork phrase images + 1)
  let image := form.image phrase
  unless form.identity? do Dialect.Region.charge (Dialect.Region.observationWork image.val)
  unless Lower.Thunk.plain image.val true || Lower.Fragment.IsFail image.val do
    throw .unsupportedSpine
  return image

/-- Recurse on original source subterms. Cached tags select original branches;
identity leaves share syntax, while real substitutions and every extra emitted
sampler occurrence consume construction quota before they are materialized. -/
def _root_.RePPL.Choir.Dialect.Region.rewriteWithForm :
    {source : Ctx} →
      {judgment : Judgment} →
      (phrase : Phrase source judgment) →
      {target : Ctx} →
      (substitution : Substitution source target) →
      Dialect.Region.Roles source →
      Lower.Thunk.Images source →
      Dialect.Region.SamplerRefs source →
      Dialect.Region.SubstitutionForm substitution →
      Dialect.Region.RewriteM
        { rewritten : Phrase target judgment // Dialect.Region.RewriteTrace (phrase.subst substitution) rewritten }
  | _, _, .normalizeTotal _, _, _, _, _, _, _ => throw .escapingTag
  | sourceContext, _, .bind (.normalizeTotal (result := normalized) region) body,
      targetContext, substitution, roles, images, references, form =>
      do
        Dialect.Region.visit form
        let regionSummary := Dialect.Region.summarize region 0
        Dialect.Region.observeWork regionSummary.observation form
        unless Dialect.Region.roleFree regionSummary roles do throw .escapingTag
        unless form.identity? do
          Dialect.Region.charge (regionSummary.nodes + Lower.Thunk.substWork region images + 1)
        let source := form.image region
        -- The identity's image is the region itself.
        let sourceSummary :=
          if form.identity? then regionSummary else Dialect.Region.summarize source.val 0
        let reckoned := Dialect.Region.construction source.val .constant
        let observations := reckoned.observations + 3 * sourceSummary.observation
        if form.identity? then Dialect.Region.observeWork observations form
        else Dialect.Region.charge observations
        let builtCost := reckoned.cost
        Dialect.Region.charge builtCost.work
        let reservation ← Dialect.Region.reserveSampler builtCost.sampler
        match built : Dialect.Region.build source.val Dialect.Region.one with
        | none => throw .unsupportedRegion
        | some (weight, sampler) =>
            do
              let found : Dialect.Region.build (region.subst substitution) Dialect.Region.one =
                  some (weight, sampler) := by
                rw [← source.property]
                exact built
              let bodyRoles : Dialect.Region.Roles (Normalized normalized :: sourceContext) :=
                Dialect.Region.Roles.extend .tag roles
              match Dialect.Region.literalMass weight with
              | .zero literal =>
                  unless Lower.Thunk.plain weight true && Lower.Thunk.plain sampler false do
                    throw .unsupportedRegion
                  let tag : Dialect.Region.KnownImage _ (Normalized normalized) := .inr (.inl .unit)
                  let selected ← rewriteWithForm body (tag.extend substitution) bodyRoles
                    (Lower.Thunk.Images.extend (4, 0) images) (references.extend none)
                    (.extendKnown tag form)
                  return ⟨selected.val, .normalizeZero found literal selected.property⟩
              | .one literal =>
                  unless Lower.Thunk.plain weight true && Lower.Thunk.plain sampler false do
                    throw .unsupportedRegion
                  let tag : Dialect.Region.KnownImage _ (Normalized normalized) :=
                    .inl (.sampler sampler)
                  let selected ← rewriteWithForm body (tag.extend substitution) bodyRoles
                    (Lower.Thunk.Images.extend (builtCost.sampler + 3, 0) images)
                    (references.extend (some (reservation, builtCost.sampler)))
                    (.extendKnown tag form)
                  return ⟨selected.val, .normalizePositive found literal (by decide) selected.property⟩
              | .unknown =>
                  do
                    Dialect.Region.charge (builtCost.mass.nodes + 6 * builtCost.sampler)
                    let samplerSummary := Dialect.Region.summarize sampler 0
                    Dialect.Region.charge (5 * samplerSummary.observation)
                    Dialect.Region.charge samplerSummary.footprint.renamed
                    unless Lower.Thunk.plain weight true && Lower.Thunk.plain sampler false do
                      throw .unsupportedRegion
                    let zeroTag : Dialect.Region.KnownImage _ (Normalized normalized) :=
                      .inr (.inl .unit)
                    let zeroSubstitution : Substitution sourceContext (.unit :: targetContext) :=
                      substitution.rename (Renaming.weaken .unit)
                    let zeroBody ← rewriteWithForm body (zeroTag.extend zeroSubstitution) bodyRoles
                      (Lower.Thunk.Images.extend (4, 0) (Dialect.Region.weakenedImages images))
                      (references.extend none) (.extendKnown zeroTag (.general form.original))
                    let positiveTag : Dialect.Region.KnownImage _ (Normalized normalized) :=
                      .inl (.sampler (sampler.weaken (.real .positive)))
                    let positiveSubstitution : Substitution sourceContext
                        ((.real .positive) :: targetContext) :=
                      substitution.rename (Renaming.weaken (.real .positive))
                    let positiveBody ← rewriteWithForm body
                      (positiveTag.extend positiveSubstitution) bodyRoles
                      (Lower.Thunk.Images.extend (builtCost.sampler + 3, 0)
                        (Dialect.Region.weakenedImages images))
                      (references.extend (some (reservation, builtCost.sampler)))
                      (.extendKnown positiveTag (.general false))
                    return ⟨(ch% match toPositive? (toReal weight) with | inl zero => zeroBody.val | inr positive => positiveBody.val),
                      .normalize (region := region) (body := body) (substitution := substitution)
                        found zeroBody.property positiveBody.property⟩
  | _, _, .bind source body, _, substitution, roles, images, references, form =>
      do
        Dialect.Region.visit form
        let newSource ← rewriteWithForm source substitution roles images references form
        let newBody ← rewriteWithForm body substitution.lift (roles.extend .ordinary) images.lift
          references.lift form.lift
        return ⟨.bind newSource.val newBody.val, .bind (initial := source) (body := body) (substitution := substitution)
          newSource.property newBody.property⟩
  | _, _, .sumCases scrutinee left right, _, substitution, roles, images, references, form =>
      do
        Dialect.Region.visit form
        let scrutineeSummary := Dialect.Region.summarize scrutinee 0
        Dialect.Region.observeWork (2 * scrutineeSummary.observation) form
        let role := match scrutinee with
          | .var boundVar => roles boundVar
          | _ => .ordinary
        let reference := match scrutinee with
          | .var boundVar => references boundVar
          | _ => none
        if role == .ordinary then
          unless Dialect.Region.roleFree scrutineeSummary roles do throw .escapingTag
        match form.sumImage scrutinee with
        | .left value image =>
            do
              let rewritten ← rewriteWithForm left (value.extend substitution)
                (roles.extend (role.payload true))
                (images.extend (Lower.Thunk.substWork scrutinee images, 0))
                (references.extend (if role == .tag then reference else none))
                (.extendKnown value form)
              return ⟨rewritten.val, .left image rewritten.property⟩
        | .right value image =>
            do
              let rewritten ← rewriteWithForm right (value.extend substitution)
                (roles.extend (role.payload false))
                (images.extend (Lower.Thunk.substWork scrutinee images, 0)) (references.extend none)
                (.extendKnown value form)
              return ⟨rewritten.val, .right image rewritten.property⟩
        | .unknown =>
            do
              let count := Lower.Thunk.substWork scrutinee images
              unless form.identity? do Dialect.Region.charge (scrutineeSummary.nodes + count + 1)
              let subjectImage := form.image scrutinee
              match image : subjectImage.val with
              | .inl value =>
                  do
                    let rewritten ← rewriteWithForm left (Substitution.push substitution value)
                      (roles.extend (role.payload true)) (images.extend (count, 0))
                      (references.extend (if role == .tag then reference else none))
                      (.general form.original)
                    return ⟨rewritten.val, .left (subjectImage.property.symm.trans image) rewritten.property⟩
              | .inr value =>
                  do
                    let rewritten ← rewriteWithForm right (Substitution.push substitution value)
                      (roles.extend (role.payload false)) (images.extend (count, 0))
                      (references.extend none) (.general form.original)
                    return ⟨rewritten.val, .right (subjectImage.property.symm.trans image) rewritten.property⟩
              | subject =>
                  do
                    unless role == .ordinary do throw .escapingTag
                    unless form.identity? do
                      Dialect.Region.charge (Dialect.Region.observationWork subject)
                    unless Lower.Thunk.plain subject true do throw .unsupportedSpine
                    let newLeft ← rewriteWithForm left substitution.lift (roles.extend .ordinary)
                      images.lift references.lift form.lift
                    let newRight ← rewriteWithForm right substitution.lift (roles.extend .ordinary)
                      images.lift references.lift form.lift
                    return ⟨.sumCases subject newLeft.val newRight.val, by
                      rw [← image, subjectImage.property]
                      exact .cases newLeft.property newRight.property⟩
  | _, _, .vmap values body, _, substitution, roles, images, references, form =>
      do
        Dialect.Region.visit form
        let newValues ← Dialect.Region.plainImage values substitution roles images form
        let newBody ← rewriteWithForm body substitution.lift (roles.extend .ordinary) images.lift
          references.lift form.lift
        return ⟨.vmap newValues.val newBody.val, by
          rw [newValues.property]
          exact .vmap newBody.property⟩
  | _, _, .lift body, _, substitution, roles, images, references, form =>
      do
        Dialect.Region.visit form
        let rewritten ← rewriteWithForm body substitution roles images references form
        return ⟨.lift rewritten.val, .lift rewritten.property⟩
  | _, _, .promote body, _, substitution, roles, images, references, form =>
      do
        Dialect.Region.visit form
        let rewritten ← rewriteWithForm body substitution roles images references form
        return ⟨.promote rewritten.val, .promote rewritten.property⟩
  | _, _, .force (.var boundVar), _, substitution, roles, images, references, form =>
      do
        Dialect.Region.observe (.force (.var boundVar)) form
        if roles boundVar == .sampler then
          Dialect.Region.observe (.force (.var boundVar)) form 2
          Dialect.Region.useSampler (references boundVar)
          match form.known? boundVar with
          | some ⟨.sampler sampler, image⟩ =>
              return ⟨sampler, .force boundVar substitution sampler image.symm⟩
          | _ =>
              do
                Dialect.Region.charge ((images boundVar).1 * (images boundVar).2)
                match image : substitution boundVar with
                | .thunk sampler => return ⟨sampler, .force boundVar substitution sampler image⟩
                | _ => throw .escapingTag
        else
          let rewritten ← Dialect.Region.plainImage (.force (.var boundVar)) substitution roles
            images form
          return ⟨rewritten.val, by rw [rewritten.property]; exact .unchanged _ _⟩
  | _, _, phrase, _, substitution, roles, images, references, form =>
      do
        Dialect.Region.visit form
        let rewritten ← Dialect.Region.plainImage phrase substitution roles images form
        return ⟨rewritten.val, by rw [rewritten.property]; exact .unchanged _ _⟩
termination_by structural _ _ phrase => phrase

/-- The detailed spine result, with one construction budget shared by both
classifier arms and every sampler capacity reservation/use. -/
def _root_.RePPL.Choir.Dialect.Region.rewriteAtResult {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Except Dialect.Region.Refusal (Phrase context judgment) :=
  ((Dialect.Region.rewriteWithForm phrase Substitution.id Dialect.Region.Roles.ordinary
        Lower.Thunk.Images.id Dialect.Region.SamplerRefs.empty .identity).run
      (Dialect.Region.WorkState.initial phrase)) |>.map
    fun result => result.1.val

def _root_.RePPL.Choir.Dialect.Region.programWork {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Nat :=
  match (Dialect.Region.rewriteWithForm phrase Substitution.id Dialect.Region.Roles.ordinary Lower.Thunk.Images.id Dialect.Region.SamplerRefs.empty .identity).run
      (Dialect.Region.WorkState.initial phrase) with
  | .error _ => Dialect.Region.regionWork + 1
  | .ok (_, state) => Dialect.Region.regionWork - state.remaining

/-- The regional law contract reads successful spine rewrites. Diagnostics
read the same result through rewriteAtResult. -/
def _root_.RePPL.Choir.Dialect.Region.rewriteAt {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Option (Phrase context judgment) :=
  (Dialect.Region.rewriteAtResult phrase).toOption

/-- Whether a phrase's law composes from its parts down to plain leaves: a
`lift`, a `bind` or a `promote` of such phrases, a case split over a plain
scrutinee or a map over plain values of such phrases, or a leaf that is plain
or, by `IsFail`, a `fail`. -/
def _root_.RePPL.Choir.Dialect.Region.Composed :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .lift body => Composed body
  | _, _, .bind source body => Composed source && Composed body
  | _, _, .sumCases scrutinee left right =>
      Lower.Thunk.plain scrutinee true && (Composed left && Composed right)
  | _, _, .vmap values body => Lower.Thunk.plain values true && Composed body
  | _, _, .promote body => Composed body
  | _, _, phrase => Lower.Thunk.plain phrase true || Lower.Fragment.IsFail phrase
termination_by structural _ _ phrase => phrase

theorem _root_.RePPL.Choir.Dialect.Region.composed_lift {context : Ctx} {result : Ty}
    (body : Code context .prob result) :
    Dialect.Region.Composed (Phrase.lift body) = Dialect.Region.Composed body :=
  rfl

theorem _root_.RePPL.Choir.Dialect.Region.composed_bind {context : Ctx} {first result : Ty}
    {left right : Grade} (source : Code context left first)
    (body : Code (first :: context) right result) :
    Dialect.Region.Composed (Phrase.bind source body) =
      (Dialect.Region.Composed source && Dialect.Region.Composed body) :=
  rfl

theorem _root_.RePPL.Choir.Dialect.Region.composed_sumCases {context : Ctx} {left right result : Ty}
    {grade : Grade} (scrutinee : Val context (.sum left right))
    (first : Code (left :: context) grade result) (second : Code (right :: context) grade result) :
    Dialect.Region.Composed (Phrase.sumCases scrutinee first second) =
      (Lower.Thunk.plain scrutinee true &&
        (Dialect.Region.Composed first && Dialect.Region.Composed second)) :=
  rfl

theorem _root_.RePPL.Choir.Dialect.Region.composed_vmap {context : Ctx} {shape : Shape}
    {argument result : Ty} {grade : Grade} (values : Val context (.tensor shape argument))
    (body : Code (argument :: context) grade result) :
    Dialect.Region.Composed (Phrase.vmap values body) =
      (Lower.Thunk.plain values true && Dialect.Region.Composed body) :=
  rfl

theorem _root_.RePPL.Choir.Dialect.Region.composed_promote {context : Ctx} {result : Ty}
    (body : Code context .sfin result) :
    Dialect.Region.Composed (Phrase.promote body) = Dialect.Region.Composed body :=
  rfl

/-- A composed phrase whose head is none of `lift`'s, `bind`'s, `sumCases`'s,
`vmap`'s and `promote`'s is a plain leaf or a
`fail`. The arms close by reduction, so the wildcard equation is never
generated. -/
theorem _root_.RePPL.Choir.Dialect.Region.composed_leaf {context : Ctx} {judgment : Judgment}
    {phrase : Phrase context judgment} (head : [27, 28, 30, 33, 36].contains phrase.ctorIdx = false)
    (composed : Dialect.Region.Composed phrase = true) :
    Lower.Thunk.plain phrase true = true ∨ Lower.Fragment.IsFail phrase = true := by
  cases phrase with
  | lift | bind | sumCases | vmap | promote => exact absurd head.symm Bool.false_ne_true
  | _ => exact Bool.or_eq_true_iff.mp composed

/-- A composed phrase is no `fix`: a `fix` is neither plain nor a `fail`. -/
theorem _root_.RePPL.Choir.Dialect.Region.composed_unfixed {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (composed : Dialect.Region.Composed phrase = true) :
    Lower.Fragment.IsFix phrase = false := by
  cases phrase with
  | fix => exact absurd composed Bool.false_ne_true
  | _ => rfl

/-- Rewrite only within the existing construction and evaluation bounds, and
only to a composed code. The walk is a certificate check on the result:
`RewriteTrace` records a kept leaf as any phrase, plain only by the rewrite's
own check where it keeps one, so no induction on the trace gives `Composed`.
A result that fails the check is an unsupported spine. -/
def _root_.RePPL.Choir.Dialect.Region.rewriteResult {context : Ctx} {result : Ty}
    (code : Code context .prob result) :
    Except Dialect.Region.Refusal (Code context .prob result) := do
  let rewritten ← Dialect.Region.rewriteAtResult code
  if Dialect.Region.Composed rewritten then
    if Dialect.Region.runs rewritten ≤ Dialect.Region.regionEvaluations then return rewritten
    else throw .evaluationBudget
  else throw .unsupportedSpine

def _root_.RePPL.Choir.Dialect.Region.rewrite {context : Ctx} {result : Ty}
    (code : Code context .prob result) : Option (Code context .prob result) :=
  (Dialect.Region.rewriteResult code).toOption

/-- What a successful program rewrite read from the spine rewrite, and that
its result is composed. -/
private theorem _root_.RePPL.Choir.Dialect.Region.rewrite_found {context : Ctx} {result : Ty}
    {code rewritten : Code context .prob result}
    (found : Dialect.Region.rewrite code = some rewritten) :
    Dialect.Region.rewriteAtResult code = .ok rewritten ∧
      Dialect.Region.Composed rewritten = true := by
  unfold Dialect.Region.rewrite Dialect.Region.rewriteResult at found
  cases ran : Dialect.Region.rewriteAtResult code with
  | error reason =>
      rw [ran] at found
      change (none : Option (Code context .prob result)) = some rewritten at found
      cases found
  | ok output =>
      rw [ran] at found
      change (if Dialect.Region.Composed output = true then
          (if Dialect.Region.runs output ≤ Dialect.Region.regionEvaluations then Except.ok output
            else Except.error Dialect.Region.Refusal.evaluationBudget)
        else Except.error Dialect.Region.Refusal.unsupportedSpine).toOption = some rewritten at found
      by_cases composed : Dialect.Region.Composed output = true
      · by_cases fits : Dialect.Region.runs output ≤ Dialect.Region.regionEvaluations
        · rw [ite_eq_left composed, ite_eq_left fits] at found
          cases found
          exact ⟨rfl, composed⟩
        · rw [ite_eq_left composed, ite_eq_right fits] at found
          change (none : Option (Code context .prob result)) = some rewritten at found
          cases found
      · rw [ite_eq_right composed] at found
        change (none : Option (Code context .prob result)) = some rewritten at found
        cases found

/-- What a successful program rewrite read from the spine rewrite. -/
theorem _root_.RePPL.Choir.Dialect.Region.rewriteAtResult_of_rewrite {context : Ctx} {result : Ty}
    {code rewritten : Code context .prob result}
    (found : Dialect.Region.rewrite code = some rewritten) :
    Dialect.Region.rewriteAtResult code = .ok rewritten :=
  (Dialect.Region.rewrite_found found).1

/-- Every successful program rewrite is composed, independently of source
safety and subsequent lowering. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.composed_rewrite {context : Ctx}
    {result : Ty} {code rewritten : Code context .prob result}
    (found : Dialect.Region.rewrite code = some rewritten) :
    Dialect.Region.Composed rewritten = true :=
  (Dialect.Region.rewrite_found found).2

/-! ### Preparing a program for the lowering -/

/-- Prepare a program by copying its known thunks, or rewriting its finite
regions when the direct preparation is outside the lowering fragment. A failed
rewrite retains its named refusal rather than returning the rejected source.
-/
def _root_.RePPL.Choir.Dialect.Region.prepareRegions {context : Ctx} {result : Ty}
    (code : Code context .prob result) :
    Except Dialect.Region.Refusal (Code context .prob result) :=
  if Lower.Fragment.Lowerable (Lower.Thunk.prepare code) = true then .ok (Lower.Thunk.prepare code)
  else (Dialect.Region.rewriteResult code).map Lower.Thunk.prepare

/-- A program that lowers after copying its known thunks is prepared directly. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.prepareRegions_of_lowerable {context : Ctx}
    {result : Ty} {code : Code context .prob result}
    (lowerable : Lower.Fragment.Lowerable (Lower.Thunk.prepare code) = true) :
    Dialect.Region.prepareRegions code = .ok (Lower.Thunk.prepare code) := by
  simp only [Dialect.Region.prepareRegions, lowerable, ite_true]

/-- Successful preparation used either the direct source or a successful
regional rewrite. Refused preparation has neither successful alternative. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.prepareRegions_cases {context : Ctx}
    {result : Ty} (code prepared : Code context .prob result)
    (found : Dialect.Region.prepareRegions code = .ok prepared) :
    (Lower.Fragment.Lowerable (Lower.Thunk.prepare code) = true ∧
        prepared = Lower.Thunk.prepare code) ∨
      (Lower.Fragment.Lowerable (Lower.Thunk.prepare code) = false ∧
        ∃ rewritten,
          Dialect.Region.rewrite code = some rewritten ∧
            prepared = Lower.Thunk.prepare rewritten) := by
  cases direct : Lower.Fragment.Lowerable (Lower.Thunk.prepare code) with
  | true =>
      rw [Dialect.Region.prepareRegions_of_lowerable direct] at found
      exact Or.inl ⟨rfl, (Except.ok.inj found).symm⟩
  | false =>
      simp only [Dialect.Region.prepareRegions, direct, Bool.false_eq_true, ite_false] at found
      cases ran : Dialect.Region.rewriteResult code with
      | error reason =>
          rw [ran] at found
          change Except.error reason = Except.ok prepared at found
          cases found
      | ok rewritten =>
          rw [ran] at found
          change Except.ok (Lower.Thunk.prepare rewritten) = Except.ok prepared at found
          have rewrittenFound : Dialect.Region.rewrite code = some rewritten := by
            unfold Dialect.Region.rewrite
            rw [ran]
            rfl
          exact Or.inr ⟨rfl, rewritten, rewrittenFound, (Except.ok.inj found).symm⟩

end RePPL.Choir.Region

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
