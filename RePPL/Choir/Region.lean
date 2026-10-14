import RePPL.Choir.Thunk
import Trust.Claim

/-! Finite measure regions: a mass and an exact sampler for each.

A region is the body of a `normalize`: code whose law is a finite measure built
from finitely many discrete choices and scores. `build` reads a region together
with a density, the weight the rest of the computation puts on the region's
result, and returns two terms: the region's mass under that density, a
nonnegative value, and a probability code that samples the region's law tilted
by the density. At every environment the tilted law is the mass times the
sampler's law (`RePPL.Choir.Region.build_answers`), with no positivity premise:
at mass zero the equation forces the tilted law to zero, and only the sampler is
left free, so any probability code answers.

So a bind needs no source rows. Its body is built at the outer density, and the
body's mass becomes the density its source is built at. A categorical source,
the primitive or the library's call (`Categorical.call?`, the view the lowering
fuses), and a finite superposition draw a lane from the tabulated weights; a sum case
splits on its scrutinee; a map multiplies its lanes' masses when the density
ignores the mapped tensor; and a nested `normalize` divides its mass by its own
untilted mass, so its scores never reach the enclosing region. A continuous
draw stays in a region only where nothing weighs its result.

`sample` is a region's sampler at density one, the program `normalize` stands
for. It refuses a region that holds a `thunk`, `force`, `mem` or `recur`
anywhere, values and densities included, before any other case is read. `build`
is its unchecked helper: nothing outside this module and its law calls it.

`rewrite` replaces each `normalize` on a program's spine by its region's
sampler. It answers only for a program with no `mem` or `recur` anywhere, no
`normalize` outside its spine of binds, cases, maps and lifts and the region
bodies it samples, and every region sampled, so what it returns is `plain` and
holds no loop. It has no fallback: a program it refuses is the caller's to
prepare some other way. Before it builds anything, it bounds what building every
region would spend, and it refuses a program whose evaluations it cannot bound.
A program it rewrites can still meet a typed refusal of the native compile,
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

open RePPL.Ch

/-- Whether a phrase holds a `thunk`, `force`, `mem` or `recur` anywhere. A
region refuses each: a suspension's law is not a finite measure the builders
read, and a forced thunk could hide a continuous draw that a density weighs. -/
def suspends : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .var _ => false
  | _, _, .unit => false
  | _, _, .bool _ => false
  | _, _, .atom _ => false
  | _, _, .atomEq left right => suspends left || suspends right
  | _, _, .indexEq left right => suspends left || suspends right
  | _, _, .indexArith _ left right => suspends left || suspends right
  | _, _, .nat _ => false
  | _, _, .real _ => false
  | _, _, .nnrat _ => false
  | _, _, .positive _ => false
  | _, _, .interval _ => false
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
  | _, _, .ite condition left right =>
      suspends condition || (suspends left || suspends right)
  | _, _, .nullary _ => false
  | _, _, .unary _ child => suspends child
  | _, _, .binary _ left right => suspends left || suspends right
  | _, _, .reduce _ _ child => suspends child
  | _, _, .tabulate body => suspends body
  | _, _, .tensorIndex tensor index => suspends tensor || suspends index
  | _, _, .listNil => false
  | _, _, .listCons head tail => suspends head || suspends tail
  | _, _, .listView child => suspends child
  | _, _, .listFold step initial values =>
      suspends step || (suspends initial || suspends values)
  | _, _, .argsNil => false
  | _, _, .argsCons first rest => suspends first || suspends rest
  | _, _, .ret value => suspends value
  | _, _, .realFn _ argument => suspends argument
  | _, _, .prim _ arguments => suspends arguments
  | _, _, .lift body => suspends body
  | _, _, .bind source body => suspends source || suspends body
  | _, _, .score weight => suspends weight
  | _, _, .normalize body => suspends body
  | _, _, .sumCases scrutinee left right =>
      suspends scrutinee || (suspends left || suspends right)
  | _, _, .superpose _ body => suspends body
  | _, _, .mem _ _ => true
  | _, _, .vmap values body => suspends values || suspends body
  | _, _, .thunk _ => true
  | _, _, .force _ => true
  | _, _, .recur _ => true
termination_by structural _ _ phrase => phrase

arm_equations suspends

/-- The type a judgment's phrase produces: a code's result and a value's type.
An argument tuple is never a region, so its entry is a placeholder. -/
@[reducible] def produces : Judgment → Ty
  | .val ty => ty
  | .code _ ty => ty
  | .args _ => .unit

/-- What `build` returns for a region: its mass under the density, and a
probability code that samples its law tilted by the density. -/
abbrev Built (context : Ctx) (result : Ty) : Type :=
  Val context .nnreal × Code context .prob result

/-- The density one. -/
def one {context : Ctx} : Val context .nnreal :=
  .nnrat 1

/-- A quotient of nonnegative values, through the real quotient. The builders
divide only by a mass that is positive wherever the source has a meaning. -/
def quotient {context : Ctx} (numerator denominator : Val context .nnreal) :
    Val context .nnreal :=
  Phrase.toNNReal (Phrase.realDiv (Phrase.nnrealToReal numerator)
    (Phrase.nnrealToReal denominator))

/-- A categorical draw's weight tensor, from its argument tuple. -/
def argumentWeights {context : Ctx} {count : Nat} :
    Args context [.tensor [count] .nnreal] → Val context (.tensor [count] .nnreal)
  | .argsCons weights _ => weights

/-- The weight a categorical draw reads at the lane at the head of the context:
the source's own weight at positive total, and one at total zero, where the
draw is uniform. -/
def lane {context : Ctx} {count : Nat} (weights : Val context (.tensor [count] .nnreal)) :
    Val (.index [count] :: context) .nnreal :=
  Phrase.ite
    (Phrase.realLt (Phrase.real 0)
      (Phrase.nnrealToReal ((Phrase.reduce .sum .nnreal weights).weaken (.index [count]))))
    (Phrase.tensorIndex (weights.weaken (.index [count])) (Phrase.var .head)) one

/-- The weights of a categorical draw tilted by a density on its lane. -/
def tilt {context : Ctx} {count : Nat} (weights : Val context (.tensor [count] .nnreal))
    (density : Val (.index [count] :: context) .nnreal) :
    Val context (.tensor [count] .nnreal) :=
  Phrase.tabulate (Phrase.nnrealMul (lane weights) density)

/-- A categorical source under a density: the tilted weights' total over the
weights' total is the mass, and the draw from the tilted weights samples. -/
def categorical {context : Ctx} (count : Nat) (nonzero : NeZero count)
    (weights : Val context (.tensor [count] .nnreal))
    (density : Val (.index [count] :: context) .nnreal) : Built context (.index [count]) :=
  (quotient (Phrase.reduce .sum .nnreal (tilt weights density))
      (Phrase.reduce .sum .nnreal (Phrase.tabulate (lane weights))),
    Phrase.prim (.categorical count nonzero true) (Phrase.argsCons (tilt weights density) Phrase.argsNil))

/-- A superposition over `[count]` lanes from its body's built lane: the lanes'
masses add, and the sampler draws a lane by its mass, then samples the lane. -/
def superposition {context : Ctx} {result : Ty} (count : Nat) (nonzero : NeZero count)
    (built : Built (.index [count] :: context) result) : Built context result :=
  (Phrase.reduce .sum .nnreal (Phrase.tabulate built.1),
    Phrase.bind (left := .prob) (right := .prob)
      (Phrase.prim (.categorical count nonzero true)
        (Phrase.argsCons (Phrase.tabulate built.1) Phrase.argsNil))
      built.2)

/-- A map from its body's mass and sampler at density one, under a density
`outer` that ignores the mapped tensor: the lanes' masses multiply, and the
sampler maps the body's sampler. -/
def product {context : Ctx} {shape : Shape} {argument result : Ty}
    (values : Val context (.tensor shape argument)) (outer : Val context .nnreal)
    (built : Built (argument :: context) result) : Built context (.tensor shape result) :=
  (Phrase.nnrealMul outer (Phrase.reduce .prod .nnreal (Phrase.tabulate
      ((built.1.rename (Renaming.lift (Renaming.weaken (.index shape)))).instantiate
        (Phrase.tensorIndex (values.weaken (.index shape)) (Phrase.var .head))))),
    Phrase.vmap values built.2)

/-- A density with its newest binder dropped, when nothing reads that binder
and the rest is pure: the factor a draw whose result nothing weighs passes on. -/
def ignored {context : Ctx} {bound : Ty} (density : Val (bound :: context) .nnreal) :
    Option (Val context .nnreal) :=
  (Finite.dropHead? density).bind fun outer => if outer.admitted then some outer else none

/-- A library categorical call, built as the primitive at the call's weights.
The call's own uniform draw and decoder are never read. -/
def called {context : Ctx} {judgment : Judgment} {phrase : Phrase context judgment}
    (call : RePPL.Distributions.Categorical.Call phrase)
    (density : Val (produces judgment :: context) .nnreal) :
    Built context (produces judgment) :=
  match call with
  | ⟨count, nonzero, weights, sameJudgment, _⟩ => by
      subst sameJudgment
      exact categorical count nonzero weights density

/-- The most lanes of a library categorical call that `build` reads.
`Categorical.call?` enumerates the lanes of a call's type before it checks the
decoder, so a phrase of a larger index type is never shown to it: a short
near miss of a huge type would otherwise cost the type's lane count. -/
def recognizedLanes : Nat := 4096

/-- Whether a type is an index of at most `recognizedLanes` lanes. -/
def fewLanes : Ty → Bool
  | .index [count] => decide (count ≤ recognizedLanes)
  | _ => false

/-- A phrase built as a library categorical call when the lowering's view reads
it as one, else as `otherwise` builds it. Only a phrase of at most
`recognizedLanes` lanes is shown to the view. -/
def recognized {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment)
    (density : Val (produces judgment :: context) .nnreal)
    (otherwise : Unit → Option (Built context (produces judgment))) :
    Option (Built context (produces judgment)) :=
  match (if fewLanes (produces judgment) then RePPL.Distributions.Categorical.call? phrase
      else none) with
  | some call => some (called call density)
  | none => otherwise ()

/-- A region's mass under `density` and its sampler tilted by `density`, or
`none` outside the fragment. The density reads the region's result at the head
of the context. -/
def build : {context : Ctx} → {judgment : Judgment} → Phrase context judgment →
    Val (produces judgment :: context) .nnreal → Option (Built context (produces judgment))
  | _, _, .ret value, density => some (density.instantiate value, Phrase.ret value)
  | _, _, .score weight, density =>
      some (Phrase.nnrealMul weight (density.instantiate Phrase.unit), Phrase.ret Phrase.unit)
  | _, _, .lift body, density => build (judgment := .code .prob _) body density
  | _, _, .realFn function argument, density =>
      (ignored density).map fun outer => (outer, Phrase.realFn function argument)
  | _, _, .prim .uniform arguments, density =>
      (ignored density).map fun outer => (outer, Phrase.prim .uniform arguments)
  | _, _, .prim (.categorical count nonzero _) arguments, density =>
      some (categorical count nonzero (argumentWeights arguments) density)
  | _, _, .bind (first := first) source body, density =>
      recognized (Phrase.bind source body) density fun _ =>
        (build body (density.rename (Renaming.lift (Renaming.weaken first)))).bind fun continued =>
          (build source continued.1).bind fun started =>
            some (started.1, Phrase.bind (left := .prob) (right := .prob) started.2 continued.2)
  | _, _, .sumCases (left := left) (right := right) scrutinee first second, density =>
      (build first (density.rename (Renaming.lift (Renaming.weaken left)))).bind fun leftBuilt =>
        (build second (density.rename (Renaming.lift (Renaming.weaken right)))).bind fun rightBuilt =>
          some (Phrase.valueSumCases scrutinee leftBuilt.1 rightBuilt.1,
            Phrase.sumCases scrutinee leftBuilt.2 rightBuilt.2)
  | _, _, .superpose (.index [count]) body, density =>
      if nonzero : count = 0 then none else
        (build body (density.rename (Renaming.lift (Renaming.weaken (.index [count]))))).map
          (superposition count ⟨nonzero⟩)
  | _, _, .vmap values body, density =>
      (ignored density).bind fun outer =>
        (build body one).map (product values outer)
  | _, _, .normalize body, density =>
      (build body density).bind fun tilted =>
        (build body one).map fun untilted => (quotient tilted.1 untilted.1, tilted.2)
  | _, _, _, _ => none
termination_by structural _ _ phrase => phrase

/-- A region's sampler: its law normalized wherever its mass is finite and
positive, or `none` when the region holds a suspension or leaves the fragment. -/
def sample {context : Ctx} {result : Ty} (region : Code context .sfin result) :
    Option (Code context .prob result) :=
  if suspends region then none else (build region one).map Prod.snd

/-- A region's mass, the value its sampler's `normalize` divides by. -/
def mass {context : Ctx} {result : Ty} (region : Code context .sfin result) :
    Option (Val context .nnreal) :=
  if suspends region then none else (build region one).map Prod.fst

/-! ### What building a program's regions spends

`build` does work the program's syntax does not show: it renames and
instantiates densities, a nested `normalize` builds its body twice, and an
instantiated density copies its value at every occurrence. `cost` bounds that
work before anything is built, from footprints of the terms the builders would
touch, and `evaluations` bounds what the built sampler does at each call.
Neither bound is proved; the pins of `Tests.ChoirRegion` check `cost` against
an instrumented replay of `build`.
-/

/-- The most walker entries the builders of all a program's regions may make,
with the nodes of the samplers they return: the scale of the thunk inliner's
`Thunk.inlineNodes`. -/
def regionWork : Nat := 2 ^ 16

/-- The most scalar evaluations a rewritten program, its regions' samplers
included, may make in one call. -/
def regionEvaluations : Nat := 2 ^ 20

/-- A count saturated just past `cap`. Sums, products and maxima of saturated
counts saturate exactly as the counts do, so a count past `cap` stays past it.
Nothing subtracts a saturated count. -/
def clip (cap value : Nat) : Nat :=
  min value (cap + 1)

/-- A count saturated past `regionWork`. -/
abbrev sat (value : Nat) : Nat :=
  clip regionWork value

/-- A variable's de Bruijn index. -/
def index : {context : Ctx} → {ty : Ty} → Var context ty → Nat
  | _, _, .head => 0
  | _, _, .tail rest => index rest + 1

/-- The sum of `weight depth index` over a phrase's variable occurrences, each
at `depth` binders beneath the phrase's root. -/
def occurrences (weight : Nat → Nat → Nat) : {context : Ctx} → {judgment : Judgment} →
    Phrase context judgment → Nat → Nat
  | _, _, .var v, depth => weight depth (index v)
  | _, _, .atomEq left right, depth
  | _, _, .indexEq left right, depth
  | _, _, .indexArith _ left right, depth
  | _, _, .pair left right, depth
  | _, _, .app left right, depth
  | _, _, .binary _ left right, depth
  | _, _, .tensorIndex left right, depth
  | _, _, .listCons left right, depth
  | _, _, .argsCons left right, depth =>
      occurrences weight left depth + occurrences weight right depth
  | _, _, .projectFirst child, depth
  | _, _, .projectSecond child, depth
  | _, _, .inl child, depth
  | _, _, .inr child, depth
  | _, _, .unary _ child, depth
  | _, _, .reduce _ _ child, depth
  | _, _, .listView child, depth
  | _, _, .ret child, depth
  | _, _, .realFn _ child, depth
  | _, _, .prim _ child, depth
  | _, _, .lift child, depth
  | _, _, .score child, depth
  | _, _, .normalize child, depth
  | _, _, .thunk child, depth
  | _, _, .force child, depth => occurrences weight child depth
  | _, _, .lam body, depth
  | _, _, .tabulate body, depth
  | _, _, .superpose _ body, depth
  | _, _, .mem _ body, depth
  | _, _, .recur body, depth => occurrences weight body (depth + 1)
  | _, _, .valueSumCases scrutinee left right, depth
  | _, _, .sumCases scrutinee left right, depth =>
      occurrences weight scrutinee depth + occurrences weight left (depth + 1) +
        occurrences weight right (depth + 1)
  | _, _, .ite condition left right, depth
  | _, _, .listFold condition left right, depth =>
      occurrences weight condition depth + occurrences weight left depth +
        occurrences weight right depth
  | _, _, .bind first body, depth
  | _, _, .vmap first body, depth =>
      occurrences weight first depth + occurrences weight body (depth + 1)
  | _, _, _, _ => 0
termination_by structural _ _ phrase => phrase

/-- Upper bounds on a phrase as the walkers see it. `nodes` counts its nodes.
The rest weigh its variable occurrences by depth: `bound` sums `r + 1` over
occurrences of variables bound `r` binders above them inside the phrase; `free`
sums `d + 2` over occurrences at depth `d` of free variables other than the
context's head; `head` sums `d + 2` over the head's occurrences; `heads` counts
them. -/
structure Footprint where
  nodes : Nat
  bound : Nat := 0
  free : Nat := 0
  head : Nat := 0
  heads : Nat := 0

/-- A phrase's footprint, exactly. -/
def footprint {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    Footprint where
  nodes := phrase.size
  bound := occurrences (fun depth index => if index < depth then index + 1 else 0) phrase 0
  free := occurrences (fun depth index => if depth < index then depth + 2 else 0) phrase 0
  head := occurrences (fun depth index => if index = depth then depth + 2 else 0) phrase 0
  heads := occurrences (fun depth index => if index = depth then 1 else 0) phrase 0

namespace Footprint

/-- A one-node constant, the density `one` among them. -/
def constant : Footprint := { nodes := 1 }

/-- The head variable. -/
def headVar : Footprint := { nodes := 1, head := 2, heads := 1 }

/-- Two phrases beneath one root, at the root's depth. -/
def join (left right : Footprint) : Footprint :=
  ⟨sat (left.nodes + right.nodes), sat (left.bound + right.bound),
    sat (left.free + right.free), sat (left.head + right.head), sat (left.heads + right.heads)⟩

/-- A footprint at least each of two. -/
def max (left right : Footprint) : Footprint :=
  ⟨Nat.max left.nodes right.nodes, Nat.max left.bound right.bound,
    Nat.max left.free right.free, Nat.max left.head right.head, Nat.max left.heads right.heads⟩

/-- With `extra` nodes above the root that bind nothing. -/
def grow (extra : Nat) (phrase : Footprint) : Footprint :=
  { phrase with nodes := sat (phrase.nodes + extra) }

/-- The walker entries of a rename by `weaken` or `lift (weaken _)`, or of a
`dropHead?`: one per node, and at an occurrence at depth `d` at most `d + 2`
renamer layers. -/
def renamed (phrase : Footprint) : Nat :=
  sat (phrase.nodes + phrase.bound + phrase.free + phrase.head)

/-- With every free occurrence a possible head, weighing `pool` in all. -/
def exposed (phrase : Footprint) (pool : Nat) : Footprint :=
  { phrase with free := pool, head := pool, heads := pool }

/-- Weakened: the head joins the other free variables. -/
def weakened (phrase : Footprint) : Footprint :=
  { phrase with free := sat (phrase.free + phrase.head), head := 0, heads := 0 }

/-- With the head dropped by `dropHead?`: any free occurrence may be the new
head. -/
def dropped (phrase : Footprint) : Footprint :=
  phrase.exposed (sat (phrase.free + phrase.head))

/-- Beneath a new binder of its head: the head's occurrences become bound, and
each free occurrence sits one binder deeper, weighing `d + 3 ≤ 2 (d + 2)`. -/
def closed (phrase : Footprint) : Footprint :=
  let bound := sat (phrase.bound + phrase.head)
  ({ phrase with nodes := sat (phrase.nodes + 1), bound := bound }).exposed (sat (2 * phrase.free))

/-- `phrase.instantiate value`: a copy of the value at each head occurrence,
whose free occurrences then sit as deep as that occurrence, weighing at most
the product of the two weights. -/
def instantiated (phrase value : Footprint) : Footprint :=
  ({ nodes := sat (phrase.nodes + phrase.heads * value.nodes),
      bound := sat (phrase.bound + phrase.heads * value.bound) } : Footprint).exposed
    (sat (phrase.free + phrase.head * (value.free + value.head)))

/-- The walker entries of `phrase.instantiate value`. A head occurrence at depth
`d` crosses `d + 1` lifted layers and weakens the value at `d` of them; any
other occurrence crosses at most its depth's layers, weakening a one-node
variable at each. -/
def instantiating (phrase value : Footprint) : Nat :=
  sat (phrase.nodes + 3 * phrase.bound + 3 * phrase.free + phrase.head * (1 + value.renamed))

end Footprint

/-- What building a region spends: the walker entries `build` makes, and bounds
on the mass's footprint and the sampler's nodes. -/
structure Cost where
  work : Nat
  mass : Footprint
  sampler : Nat

/-- `lane weights`: the weights twice, weakened, the head once, and eight nodes. -/
def laneOf (weights : Footprint) : Footprint :=
  ((weights.grow 1).weakened.join weights.weakened).join Footprint.headVar |>.grow 6

/-- `categorical` at weights and a density: `lane` runs three times, each
weakening the weights twice. The density is shared, never walked. -/
def categoricalCost (weights density : Footprint) : Cost :=
  let tilt := ((laneOf weights).join density).grow 1 |>.closed
  { work := sat (3 * ((weights.grow 1).renamed + weights.renamed) + 48)
    mass := (tilt.join (laneOf weights).closed).grow 6
    sampler := sat (tilt.nodes + 3) }

/-- The footprint of what a `ret` returns, and of a constant otherwise: the
weights of a library call when its source is one. -/
def returned {context : Ctx} {judgment : Judgment} : Phrase context judgment → Footprint
  | .ret value => footprint value
  | _ => .constant

/-- The lanes `recognized` shows `Categorical.call?`. It reads at most 47
nodes a lane: the lane's enumeration, and one turn of `turnsIs?`'s scan, 45
nodes and its check. A bind charges 48 a lane. -/
def readLanes : Ty → Nat
  | .index [count] => if count ≤ recognizedLanes then count else 0
  | _ => 0

/-- What `build` spends on a region at a density of footprint `density`, arm
for arm. A bind charges both of `recognized`'s routes without running the
view, and a `normalize` charges its body's cost twice: the cost is monotone in
the density, and the density one is the least footprint. -/
def cost : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Footprint →
    Cost
  | _, _, .ret value, density =>
      ⟨sat (density.instantiating (footprint value) + 2),
        density.instantiated (footprint value), sat ((footprint value).nodes + 1)⟩
  | _, _, .score weight, density =>
      ⟨sat (density.instantiating .constant + 4),
        ((footprint weight).join (density.instantiated .constant)).grow 1, 2⟩
  | _, _, .lift body, density =>
      let built := cost body density
      { built with work := sat (built.work + 1) }
  | _, _, .realFn _ argument, density
  | _, _, .prim .uniform argument, density =>
      ⟨sat (density.renamed + density.nodes + 2), density.dropped,
        sat ((footprint argument).nodes + 1)⟩
  | _, _, .prim (.categorical _ _ _) arguments, density =>
      let built := categoricalCost (footprint arguments) density
      { built with work := sat (built.work + 1) }
  | _, _, .bind (result := result) source body, density =>
      let continued := cost body density
      let started := cost source continued.mass
      let called := categoricalCost (returned source) density
      let lanes := readLanes result
      ⟨sat (density.renamed + continued.work + started.work + 48 * lanes + called.work + 64),
        started.mass.max called.mass,
        Nat.max (sat (started.sampler + continued.sampler + 1)) called.sampler⟩
  | _, _, .sumCases scrutinee left right, density =>
      let leftBuilt := cost left density
      let rightBuilt := cost right density
      ⟨sat (2 * density.renamed + leftBuilt.work + rightBuilt.work + 3),
        ((footprint scrutinee).join (leftBuilt.mass.closed.join rightBuilt.mass.closed)).grow 1,
        sat ((footprint scrutinee).nodes + leftBuilt.sampler + rightBuilt.sampler + 1)⟩
  | _, _, .superpose (.index [_]) body, density =>
      let built := cost body density
      ⟨sat (density.renamed + built.work + 8), built.mass.closed.grow 1,
        sat (built.mass.closed.nodes + built.sampler + 4)⟩
  | _, _, .vmap values body, density =>
      let built := cost body .constant
      let entry := ((footprint values).weakened.join .headVar).grow 1
      ⟨sat (density.renamed + density.nodes + built.work + built.mass.renamed +
          (footprint values).renamed + built.mass.instantiating entry + 8),
        (density.dropped.join (built.mass.instantiated entry).closed).grow 2,
        sat ((footprint values).nodes + built.sampler + 1)⟩
  | _, _, .normalize body, density =>
      let built := cost body density
      ⟨sat (2 * built.work + 5), (built.mass.join built.mass).grow 4, built.sampler⟩
  | _, _, _, _ => ⟨1, .constant, 0⟩
termination_by structural _ _ phrase => phrase

/-- What building every region on a program's spine spends, with the nodes of
their samplers, as `rewriteAt` reads the spine. -/
def programWork : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Nat
  | _, _, .normalize body =>
      let built := cost body .constant
      sat (built.work + built.sampler)
  | _, _, .bind source body => sat (programWork source + programWork body)
  | _, _, .sumCases _ left right => sat (programWork left + programWork right)
  | _, _, .vmap _ body => programWork body
  | _, _, .lift body => programWork body
  | _, _, _ => 0
termination_by structural _ _ phrase => phrase

/-- Whether a type holds a function or a suspension anywhere. -/
def callable : Ty → Bool
  | .arrow _ _ => true
  | .thunk _ _ => true
  | .product left right => callable left || callable right
  | .sum left right => callable left || callable right
  | .tensor _ element => callable element
  | .list element => callable element
  | _ => false

/-- The entries of a shape, saturated past `regionEvaluations`. -/
def extent (shape : Shape) : Nat :=
  clip regionEvaluations (shape.foldr (· * ·) 1)

/-- Past `regionEvaluations`: a phrase whose evaluations one walk cannot bound. -/
def unbounded : Nat := regionEvaluations + 1

/-- Whether a type holds a list anywhere. -/
def listed : Ty → Bool
  | .list _ => true
  | .product left right | .sum left right => listed left || listed right
  | .tensor _ element => listed element
  | _ => false

/-- The words a value of this type crosses in, at least one, by the lane rule
of `Ty.lanes`, saturated past `regionEvaluations`. A list's words depend on its
length, which no type bounds, so a type that holds one is `unbounded`. -/
def scalars (ty : Ty) : Nat :=
  if listed ty then unbounded else clip regionEvaluations (Nat.max 1 ty.lanes)

/-- The words a phrase's value takes: its node writes them at most once a run,
whether it builds the value, copies it into a pair, a map's entry or a case's
result, or returns it. -/
def written {context : Ctx} {judgment : Judgment} (_ : Phrase context judgment) : Nat :=
  scalars (produces judgment)

/-- Whether a bind's source type is a weight tensor the lowering may fuse into
a categorical of more than `recognizedLanes` lanes. -/
def fusedPast : Ty → Bool
  | .tensor [count] .nnreal => recognizedLanes < count
  | _ => false

/-- A bound on the scalar evaluations one run of a phrase makes below its root,
saturated past `regionEvaluations`: each child counts the words of its value
and its own evaluations, and `runs` adds the root's words. Both arms of every
choice count; a map or a table counts its body once per entry, and once at
extent zero; a categorical counts five a lane: its prefix sums, the three
passes of a guide table and one scan of them. It is `unbounded` at a value that
holds a list, at a list fold, whose step runs once per element, at a binder of
a type that holds a function, used or not, which could call one body many
times, at a thunk or a force, whose body a force runs again, at `mem` and
`recur`, and at a categorical of more than `recognizedLanes` lanes, seen or
fused. With no function bound to a variable, nothing shares a function: an
application may return one, but each `lam` runs at most once for each run of
the expression that holds it, so its body counts once per occurrence. -/
def evaluations : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Nat
  | _, _, .atomEq left right
  | _, _, .indexEq left right
  | _, _, .indexArith _ left right
  | _, _, .pair left right
  | _, _, .app left right
  | _, _, .binary _ left right
  | _, _, .tensorIndex left right
  | _, _, .listCons left right
  | _, _, .argsCons left right => clip regionEvaluations
      (written left + evaluations left + written right + evaluations right)
  | _, _, .projectFirst child
  | _, _, .projectSecond child
  | _, _, .inl child
  | _, _, .inr child
  | _, _, .unary _ child
  | _, _, .listView child
  | _, _, .ret child
  | _, _, .realFn _ child
  | _, _, .lift child
  | _, _, .score child
  | _, _, .normalize child => clip regionEvaluations (written child + evaluations child)
  | _, _, .valueSumCases (left := left) (right := right) scrutinee first second
  | _, _, .sumCases (left := left) (right := right) scrutinee first second =>
      if callable left || callable right then unbounded else clip regionEvaluations
        (written scrutinee + evaluations scrutinee + written first + evaluations first +
          written second + evaluations second)
  | _, _, .ite condition first second => clip regionEvaluations
      (written condition + evaluations condition + written first + evaluations first +
        written second + evaluations second)
  | _, _, .lam (argument := argument) body
  | _, _, .superpose (index := argument) _ body =>
      if callable argument then unbounded else
        clip regionEvaluations (written body + evaluations body)
  | _, _, .reduce (shape := shape) _ _ child =>
      clip regionEvaluations (written child + evaluations child + extent shape)
  | _, _, .tabulate (shape := shape) body =>
      clip regionEvaluations (Nat.max 1 (extent shape) * (written body + evaluations body))
  | _, _, .vmap (shape := shape) (argument := argument) values body =>
      if callable argument then unbounded else clip regionEvaluations
        (written values + evaluations values +
          Nat.max 1 (extent shape) * (written body + evaluations body))
  | _, _, .prim (.categorical count _ _) arguments =>
      if recognizedLanes < count then unbounded else
        clip regionEvaluations (written arguments + evaluations arguments + 5 * count)
  | _, _, .prim _ arguments =>
      clip regionEvaluations (written arguments + evaluations arguments)
  | _, _, .bind (first := first) source body =>
      if callable first || fusedPast first then unbounded else clip regionEvaluations
        (written source + evaluations source + written body + evaluations body)
  | _, _, .listFold _ _ _
  | _, _, .mem _ _
  | _, _, .thunk _
  | _, _, .force _
  | _, _, .recur _ => unbounded
  | _, _, _ => 0
termination_by structural _ _ phrase => phrase

/-- The words a function's final result takes, through every curried arrow. -/
def answered : Ty → Nat
  | .arrow _ result => answered result
  | ty => scalars ty

/-- The words the native call writes out past a phrase's own value: a program
that returns a function is applied to its argument once, and the result is
exported. Any other value is exported as it is. -/
def exported : Ty → Nat
  | .arrow _ result => answered result
  | _ => 0

/-- `evaluations` with the words of the phrase's own value and of what the call
exports: what one run of the whole phrase makes. -/
def runs {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) : Nat :=
  clip regionEvaluations
    (written phrase + exported (produces judgment) + evaluations phrase)

/-! ### Rewriting a program's regions -/

/-- Each `normalize` on the spine replaced by its region's plain sampler, or
`none`. The spine is binds, cases, maps and lifts; everything else must be
`plain`, so a `normalize` off the spine, a `mem` or a `recur` refuses. A case
scrutinee and map values stay as written. -/
def rewriteAt : {context : Ctx} → {judgment : Judgment} → Phrase context judgment →
    Option (Phrase context judgment)
  | _, _, .normalize body =>
      (sample body).bind fun sampler => if Thunk.plain sampler true then some sampler else none
  | _, _, .bind source body =>
      (rewriteAt source).bind fun newSource =>
        (rewriteAt body).map fun newBody => Phrase.bind newSource newBody
  | _, _, .sumCases scrutinee left right =>
      if Thunk.plain scrutinee true then
        (rewriteAt left).bind fun newLeft =>
          (rewriteAt right).map fun newRight => Phrase.sumCases scrutinee newLeft newRight
      else none
  | _, _, .vmap values body =>
      if Thunk.plain values true then
        (rewriteAt body).map fun newBody => Phrase.vmap values newBody
      else none
  | _, _, .lift body => (rewriteAt body).map Phrase.lift
  | _, _, phrase => if Thunk.plain phrase true then some phrase else none
termination_by structural _ _ phrase => phrase

/-- A program with each region on its spine replaced by its sampler, when
every region is sampled, nothing loops or memoizes, building them all spends at
most `regionWork`, and the whole rewritten program makes at most
`regionEvaluations` evaluations a call. So a rewritten program that still holds
a thunk, a force, a fold or a binder of a type holding a function, used or not,
outside its regions too, is refused; a form only a discarded mass held is not
read. The spine is walked a bounded number of times, at a cost linear in the
program's size. -/
def rewrite {context : Ctx} {result : Ty} (code : Code context .prob result) :
    Option (Code context .prob result) :=
  if programWork code ≤ regionWork then
    (rewriteAt code).bind fun rewritten =>
      if runs rewritten ≤ regionEvaluations then some rewritten else none
  else none

/-! ### Preparing a program for the lowering -/

/-- A program prepared for the lowering: its thunks copied (`Thunk.prepare`)
when that lowers, and otherwise its regions rewritten to their samplers first.
The regions are rewritten only for a program the lowering would otherwise
refuse, so every program that lowers with its thunks copied lowers as before. -/
def prepareRegions {context : Ctx} {result : Ty} (code : Code context .prob result) :
    Code context .prob result :=
  if Lowerable (Thunk.prepare code) = true then Thunk.prepare code
  else
    match rewrite code with
    | some rewritten => Thunk.prepare rewritten
    | none => Thunk.prepare code

/-- A program that lowers with its thunks copied is prepared that way. -/
@[trust_claim] theorem prepareRegions_of_lowerable {context : Ctx} {result : Ty}
    {code : Code context .prob result} (lowerable : Lowerable (Thunk.prepare code) = true) :
    prepareRegions code = Thunk.prepare code := by
  simp only [prepareRegions, lowerable, ite_true]

/-- A prepared program is the program with its thunks copied, or, only where
that is refused, its rewriting with its thunks copied. -/
@[trust_claim] theorem prepareRegions_cases {context : Ctx} {result : Ty}
    (code : Code context .prob result) :
    prepareRegions code = Thunk.prepare code ∨
      (Lowerable (Thunk.prepare code) = false ∧ ∃ rewritten, rewrite code = some rewritten ∧
        prepareRegions code = Thunk.prepare rewritten) := by
  by_cases lowerable : Lowerable (Thunk.prepare code) = true
  · exact Or.inl (prepareRegions_of_lowerable lowerable)
  · have refused : Lowerable (Thunk.prepare code) = false := Bool.eq_false_iff.mpr lowerable
    cases found : rewrite code with
    | none => left; simp only [prepareRegions, refused, found, Bool.false_eq_true, ite_false]
    | some rewritten =>
        right
        exact ⟨refused, rewritten, rfl, by
          simp only [prepareRegions, refused, found, Bool.false_eq_true, ite_false]⟩

end RePPL.Choir.Region
