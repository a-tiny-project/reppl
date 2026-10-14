import RePPL.Ch.HigherOrder.Reads
import Problib.Measure.Kernel.FoldList
import Trust.Claim

/-! # Families of latents a statistic summarizes

A family names a latent state that a program need not sample. The latent is a
list that draws append to. A statistic is a value the residual program
computes, and `relateK` gives the law of the latent at a statistic. Drawing one
more node, entering a block of nodes and scoring an observation each send the
law at a statistic to a weight times the law at a moved statistic
(`Kernel.Summarizes`), so a program that draws and scores can carry the
statistic and never the latent.

The moves are functions on syntax. A family may emit a closed form on one input
and a library fold on another. A move's contract is its purity and its value,
which is the move on the statistics' values (`extendFn`, `updateFn`, `entryFn`,
`weightFn`). The classifier reads only the contracts.

A family lists the callees whose calls it reads. A call is a callee with its
arguments substituted, so a read sees the arguments as a substitution, and its
law is about the callee at the arguments' values. Finding a call in a program
is a guess with no law, which the classifier's source equation checks.
`readDraw` reads a call whose arguments may mention the latent as one more row
or one more block, with the view that reads the drawn value back from the
grown latent. `readScore` reads a call as an observation. `affine?` reads a
real over the latent as coefficients and an offset, and `affineView` writes
those back as a real. The laws of a read hold where it answers. Where one
refuses, `drawRefusal`, `scoreRefusal` and `affineRefusal` give the family's
reason, which has no law.

`sample` draws a value that reads the latent, from a statistic alone.
-/

set_option autoImplicit false

namespace RePPL.Ag.Elimination

open Ch Ch.Semantics
open Ch.HigherOrder (Interpretable FirstOrderInterpretation)
open Problib Problib.Measure Problib.Real

/-- The latent's carrier: a list that each draw appends to. -/
abbrev Latent (element : Ty) : Type := List (element.denote base)

/-- The latent's measurable space. -/
noncomputable abbrev latentSpace {element : Ty} (elementType : FirstOrder element) :
    Space (Latent element) :=
  (FirstOrder.list elementType).space

/-- A value over the latent and a residual context, read at a residual
environment as a function of the latent. -/
noncomputable abbrev readAt {element : Ty} {context : Ctx} {ty : Ty}
    (value : Val (.list element :: context) ty) (pure : Pure value)
    (environment : Env base context) : Latent element → ty.denote base :=
  fun latent => value.eval base pure (latent, environment)

/-- A pure value over the latent reads measurably at every residual
environment. -/
@[trust_claim] theorem readAt_measurable {element : Ty} {context : Ctx} {ty : Ty}
    (elementType : FirstOrder element) (contextType : FirstOrderContext context)
    (resultType : FirstOrder ty) (value : Val (.list element :: context) ty) (pure : Pure value)
    (environment : Env base context) :
    MeasurableMap (latentSpace elementType) resultType.space (readAt value pure environment) :=
  MeasurableMap.comp
    (ValueMeasurable.of_pure (FirstOrderContext.cons (.list elementType) contextType) resultType
      value pure)
    (Space.pair_measurable (MeasurableMap.identity (latentSpace elementType))
      (MeasurableMap.constant (latentSpace elementType) contextType.space environment))

/-- A draw read as a step of the latent: one more row, or one more block. The
view reads the drawn value back from the grown latent. -/
inductive DrawRead (row block element : Ty) (context : Ctx) (ty : Ty) : Type where
  | row (parameters : Val context row) (view : Val (.list element :: context) ty)
  | block (parameters : Val context block) (view : Val (.list element :: context) ty)

/-- The view of a read draw. -/
def DrawRead.view {row block element : Ty} {context : Ctx} {ty : Ty} :
    DrawRead row block element context ty → Val (.list element :: context) ty
  | .row _ view => view
  | .block _ view => view

/-- A family of latents: the statistic's and the latent's types, the law a
statistic relates to, the moves with their contracts, the reads with their
laws, and the sampler. -/
structure Family where
  /-- The statistic, a value the residual computes. -/
  stat : Ty
  /-- One node of the latent. The latent is a list of them. -/
  element : Ty
  /-- The parameters of one more node. -/
  row : Ty
  /-- The parameters of a block of nodes. -/
  block : Ty
  /-- An observation of the latent. -/
  obs : Ty
  /-- The coefficients of a real that reads the latent affinely. -/
  coefficients : Ty
  statFirstOrder : FirstOrder stat
  elementFirstOrder : FirstOrder element
  coefficientsFirstOrder : FirstOrder coefficients
  /-- The callees whose calls the reads recognize. -/
  heads : List Lean.Name

  -- The law a statistic relates to.

  /-- The statistics the laws are stated at. -/
  Valid : stat.denote base → Prop
  /-- The latent's length at a statistic. -/
  dim : stat.denote base → Nat
  /-- The latent's law at a statistic. -/
  relateK : stat.denote base → Measure (latentSpace elementFirstOrder)
  relateK_probability : ∀ s, Valid s → Measure.IsProbability (relateK s)
  relateK_length : ∀ s, Valid s → (relateK s).AE fun latent => latent.length = dim s

  -- The steps, and the moves that summarize them.

  /-- Draw one more node and append it. -/
  rowDraw : row.denote base →
    Kernel (latentSpace elementFirstOrder) (latentSpace elementFirstOrder)
  /-- Draw a block of nodes and append them. -/
  blockDraw : block.denote base →
    Kernel (latentSpace elementFirstOrder) (latentSpace elementFirstOrder)
  /-- An observation's likelihood at a latent. -/
  likelihood : obs.denote base → Latent element → ENNReal
  /-- Weight a latent by an observation's likelihood. -/
  observe : obs.denote base →
    Kernel (latentSpace elementFirstOrder) (latentSpace elementFirstOrder)
  observe_apply : ∀ o latent, observe o latent =
    Measure.smul (likelihood o latent) (Measure.dirac (latentSpace elementFirstOrder) latent)
  /-- A draw only appends: the grown latent begins with the old one. -/
  rowDraw_prefix : ∀ r latent, (rowDraw r latent).AE fun grown => ∃ rest, grown = latent ++ rest
  blockDraw_prefix : ∀ b latent,
    (blockDraw b latent).AE fun grown => ∃ rest, grown = latent ++ rest
  /-- The statistic before any draw. -/
  emptyFn : stat.denote base
  extendFn : stat.denote base → row.denote base → stat.denote base
  entryFn : stat.denote base → block.denote base → stat.denote base
  updateFn : stat.denote base → obs.denote base → stat.denote base
  weightFn : stat.denote base → obs.denote base → NNReal
  empty_valid : Valid emptyFn
  empty_dim : dim emptyFn = 0
  relateK_empty : relateK emptyFn = Measure.dirac (latentSpace elementFirstOrder) []
  extend_summarizes : Kernel.Summarizes relateK Valid rowDraw extendFn fun _ _ => ENNReal.one
  entry_summarizes : Kernel.Summarizes relateK Valid blockDraw entryFn fun _ _ => ENNReal.one
  update_summarizes : Kernel.Summarizes relateK Valid observe updateFn
    fun s o => ENNReal.finite (weightFn s o)
  dim_extend : ∀ s r, dim (extendFn s r) = dim s + 1
  dim_entry : ∀ s b, dim s ≤ dim (entryFn s b)
  dim_update : ∀ s o, dim (updateFn s o) = dim s
  weight_positive : ∀ s o, Valid s → weightFn s o ≠ NNReal.zero

  -- The moves on syntax. Each is pure on pure arguments and evaluates to its
  -- function on the arguments' values.

  empty : {context : Ctx} → Val context stat
  extend : {context : Ctx} → Val context stat → Val context row → Val context stat
  entry : {context : Ctx} → Val context stat → Val context block → Val context stat
  update : {context : Ctx} → Val context stat → Val context obs → Val context stat
  weight : {context : Ctx} → Val context stat → Val context obs → Val context .nnreal
  empty_pure : ∀ {context : Ctx}, Pure (empty (context := context))
  extend_pure : ∀ {context : Ctx} {s : Val context stat} {r : Val context row},
    Pure s → Pure r → Pure (extend s r)
  entry_pure : ∀ {context : Ctx} {s : Val context stat} {b : Val context block},
    Pure s → Pure b → Pure (entry s b)
  update_pure : ∀ {context : Ctx} {s : Val context stat} {o : Val context obs},
    Pure s → Pure o → Pure (update s o)
  weight_pure : ∀ {context : Ctx} {s : Val context stat} {o : Val context obs},
    Pure s → Pure o → Pure (weight s o)
  empty_eval : ∀ {context : Ctx} (environment : Env base context),
    (empty (context := context)).eval base empty_pure environment = emptyFn
  extend_eval : ∀ {context : Ctx} {s : Val context stat} {r : Val context row}
    (sPure : Pure s) (rPure : Pure r) (environment : Env base context),
    (extend s r).eval base (extend_pure sPure rPure) environment =
      extendFn (s.eval base sPure environment) (r.eval base rPure environment)
  entry_eval : ∀ {context : Ctx} {s : Val context stat} {b : Val context block}
    (sPure : Pure s) (bPure : Pure b) (environment : Env base context),
    (entry s b).eval base (entry_pure sPure bPure) environment =
      entryFn (s.eval base sPure environment) (b.eval base bPure environment)
  update_eval : ∀ {context : Ctx} {s : Val context stat} {o : Val context obs}
    (sPure : Pure s) (oPure : Pure o) (environment : Env base context),
    (update s o).eval base (update_pure sPure oPure) environment =
      updateFn (s.eval base sPure environment) (o.eval base oPure environment)
  weight_eval : ∀ {context : Ctx} {s : Val context stat} {o : Val context obs}
    (sPure : Pure s) (oPure : Pure o) (environment : Env base context),
    (weight s o).eval base (weight_pure sPure oPure) environment =
      weightFn (s.eval base sPure environment) (o.eval base oPure environment)

  -- The calls. A family lists the callees whose calls it reads. A call is a
  -- callee with its arguments substituted, so a read sees the arguments as a
  -- substitution and its law is about the callee at their values. Finding a
  -- call in a program is a guess with no law: the classifier's source equation
  -- checks it.

  /-- The callees whose draws the family reads. -/
  DrawHead : Type
  drawParameters : DrawHead → Ctx
  drawResult : DrawHead → Ty
  drawCallee : (head : DrawHead) → Code (drawParameters head) .prob (drawResult head)
  drawParametersFirstOrder : ∀ head, FirstOrderContext (drawParameters head)
  drawResultFirstOrder : ∀ head, FirstOrder (drawResult head)
  drawCallee_interpretable : ∀ head, Interpretable (drawCallee head)
  /-- Guess the call a draw is. -/
  drawCall? : {context : Ctx} → {ty : Ty} → Code context .prob ty →
    Option ((head : DrawHead) × Substitution (drawParameters head) context)
  /-- The callees whose scores the family reads. -/
  ScoreHead : Type
  scoreParameters : ScoreHead → Ctx
  scoreCallee : (head : ScoreHead) → Val (scoreParameters head) .nnreal
  scoreCallee_pure : ∀ head, Pure (scoreCallee head)
  /-- Guess the call a score is. -/
  scoreCall? : {context : Ctx} → Val context .nnreal →
    Option ((head : ScoreHead) × Substitution (scoreParameters head) context)

  -- The reads. Each answers or refuses, and its laws hold where it answers.
  -- The latent is the head of the context the arguments live in.

  /-- Read a draw at a statistic as one more row or block. The size is the
  latent's length where the classifier knows it. -/
  readDraw : {context : Ctx} → Val context stat → Option Nat → (head : DrawHead) →
    Substitution (drawParameters head) (.list element :: context) →
    Option (DrawRead row block element context (drawResult head))
  /-- Read a score at a statistic as an observation. -/
  readScore : {context : Ctx} → Val context stat → (head : ScoreHead) →
    Substitution (scoreParameters head) (.list element :: context) → Option (Val context obs)
  /-- At a latent of the statistic's length, the row's step followed by the
  view is the callee's law at the arguments. -/
  readDraw_row : ∀ {context : Ctx} {s : Val context stat} {size : Option Nat} {head : DrawHead}
    {arguments : Substitution (drawParameters head) (.list element :: context)}
    {r : Val context row} {view : Val (.list element :: context) (drawResult head)},
    readDraw s size head arguments = some (.row r view) →
    ∀ (sPure : Pure s) (rPure : Pure r) (viewPure : Pure view)
      (argumentsPure : ∀ {ty : Ty} (boundVar : Var (drawParameters head) ty),
        Pure (arguments boundVar))
      (contextType : FirstOrderContext context)
      (environment : Env base context) (latent : Latent element),
      Valid (s.eval base sPure environment) →
      (∀ count, size = some count → dim (s.eval base sPure environment) = count) →
      latent.length = dim (s.eval base sPure environment) →
      (rowDraw (r.eval base rPure environment) latent).map (readAt view viewPure environment)
          (readAt_measurable elementFirstOrder contextType (drawResultFirstOrder head) view
            viewPure environment) =
        (⟨drawCallee_interpretable head⟩ : FirstOrderInterpretation
          (drawParametersFirstOrder head) (drawResultFirstOrder head) (drawCallee head)).kernel
          (arguments.eval base argumentsPure (latent, environment))
  /-- A row's view reads the latent only below the grown length. -/
  readDraw_row_local : ∀ {context : Ctx} {s : Val context stat} {size : Option Nat}
    {head : DrawHead} {arguments : Substitution (drawParameters head) (.list element :: context)}
    {r : Val context row} {view : Val (.list element :: context) (drawResult head)},
    readDraw s size head arguments = some (.row r view) →
    ∀ (sPure : Pure s) (rPure : Pure r) (viewPure : Pure view)
      (environment : Env base context) (latent rest : Latent element),
      (∀ count, size = some count → dim (s.eval base sPure environment) = count) →
      latent.length =
        dim (extendFn (s.eval base sPure environment) (r.eval base rPure environment)) →
      readAt view viewPure environment (latent ++ rest) = readAt view viewPure environment latent
  /-- At a latent of the statistic's length, the block's step followed by the
  view is the callee's law at the arguments. -/
  readDraw_block : ∀ {context : Ctx} {s : Val context stat} {size : Option Nat}
    {head : DrawHead} {arguments : Substitution (drawParameters head) (.list element :: context)}
    {b : Val context block} {view : Val (.list element :: context) (drawResult head)},
    readDraw s size head arguments = some (.block b view) →
    ∀ (sPure : Pure s) (bPure : Pure b) (viewPure : Pure view)
      (argumentsPure : ∀ {ty : Ty} (boundVar : Var (drawParameters head) ty),
        Pure (arguments boundVar))
      (contextType : FirstOrderContext context)
      (environment : Env base context) (latent : Latent element),
      Valid (s.eval base sPure environment) →
      (∀ count, size = some count → dim (s.eval base sPure environment) = count) →
      latent.length = dim (s.eval base sPure environment) →
      (blockDraw (b.eval base bPure environment) latent).map (readAt view viewPure environment)
          (readAt_measurable elementFirstOrder contextType (drawResultFirstOrder head) view
            viewPure environment) =
        (⟨drawCallee_interpretable head⟩ : FirstOrderInterpretation
          (drawParametersFirstOrder head) (drawResultFirstOrder head) (drawCallee head)).kernel
          (arguments.eval base argumentsPure (latent, environment))
  /-- A block's view reads the latent only below the grown length. -/
  readDraw_block_local : ∀ {context : Ctx} {s : Val context stat} {size : Option Nat}
    {head : DrawHead} {arguments : Substitution (drawParameters head) (.list element :: context)}
    {b : Val context block} {view : Val (.list element :: context) (drawResult head)},
    readDraw s size head arguments = some (.block b view) →
    ∀ (sPure : Pure s) (bPure : Pure b) (viewPure : Pure view)
      (environment : Env base context) (latent rest : Latent element),
      (∀ count, size = some count → dim (s.eval base sPure environment) = count) →
      latent.length =
        dim (entryFn (s.eval base sPure environment) (b.eval base bPure environment)) →
      readAt view viewPure environment (latent ++ rest) = readAt view viewPure environment latent
  /-- At a latent of the statistic's length, the callee's score at the
  arguments is the observation's likelihood. -/
  readScore_law : ∀ {context : Ctx} {s : Val context stat} {head : ScoreHead}
    {arguments : Substitution (scoreParameters head) (.list element :: context)}
    {o : Val context obs},
    readScore s head arguments = some o →
    ∀ (sPure : Pure s) (oPure : Pure o)
      (argumentsPure : ∀ {ty : Ty} (boundVar : Var (scoreParameters head) ty),
        Pure (arguments boundVar))
      (environment : Env base context) (latent : Latent element),
      Valid (s.eval base sPure environment) →
      latent.length = dim (s.eval base sPure environment) →
      ENNReal.finite ((scoreCallee head).eval base (scoreCallee_pure head)
          (arguments.eval base argumentsPure (latent, environment))) =
        likelihood (o.eval base oPure environment) latent

  -- Affine reals over the latent.

  /-- A real with these coefficients and this offset, at a latent. -/
  affineFn : coefficients.denote base → (Ty.real).denote base → Latent element →
    (Ty.real).denote base
  /-- Read a real over the latent as coefficients and an offset. -/
  affine? : {context : Ctx} → Val (.list element :: context) .real →
    Option (Val context coefficients × Val context .real)
  /-- Write coefficients and an offset as a real over the latent. -/
  affineView : {context : Ctx} → Val context coefficients → Val context .real →
    Val (.list element :: context) .real
  affineView_pure : ∀ {context : Ctx} {c : Val context coefficients} {o : Val context .real},
    Pure c → Pure o → Pure (affineView c o)
  affineView_eval : ∀ {context : Ctx} {c : Val context coefficients} {o : Val context .real}
    (cPure : Pure c) (oPure : Pure o) (environment : Env base context)
    (latent : Latent element),
    readAt (affineView c o) (affineView_pure cPure oPure) environment latent =
      affineFn (c.eval base cPure environment) (o.eval base oPure environment) latent
  /-- A read real is its coefficients and offset at every latent. -/
  affine_eval : ∀ {context : Ctx} {value : Val (.list element :: context) .real}
    {c : Val context coefficients} {o : Val context .real},
    affine? value = some (c, o) →
    ∀ (valuePure : Pure value) (cPure : Pure c) (oPure : Pure o)
      (environment : Env base context) (latent : Latent element),
      readAt value valuePure environment latent =
        affineFn (c.eval base cPure environment) (o.eval base oPure environment) latent

  -- Why a read refused, where the family can say. Each takes the arguments of
  -- the read it explains and has no law: a reason is shown and proves nothing.

  drawRefusal : {context : Ctx} → Val context stat → Option Nat → (head : DrawHead) →
    Substitution (drawParameters head) (.list element :: context) → Option String
  scoreRefusal : {context : Ctx} → Val context stat → (head : ScoreHead) →
    Substitution (scoreParameters head) (.list element :: context) → Option String
  affineRefusal : {context : Ctx} → Val (.list element :: context) .real → Option String

  -- The sampler.

  /-- Draw a value that reads the latent, from a statistic. The size is the
  latent's length where the classifier knows it. -/
  sample : {context : Ctx} → {ty : Ty} → Val context stat → Option Nat →
    Val (.list element :: context) ty → Code context .prob ty
  sample_interpretable : ∀ {context : Ctx} {ty : Ty} {s : Val context stat} {size : Option Nat}
    {value : Val (.list element :: context) ty},
    Pure s → Pure value → Interpretable (sample s size value)
  /-- The sampler's law is the latent's law at the statistic, read through the
  value. -/
  sample_law : ∀ {context : Ctx} {ty : Ty} {s : Val context stat} {size : Option Nat}
    {value : Val (.list element :: context) ty} (sPure : Pure s) (valuePure : Pure value)
    (contextType : FirstOrderContext context) (resultType : FirstOrder ty)
    (j : FirstOrderInterpretation contextType resultType (sample s size value))
    (environment : Env base context),
    Valid (s.eval base sPure environment) →
    (∀ count, size = some count → dim (s.eval base sPure environment) = count) →
    j.kernel environment =
      (relateK (s.eval base sPure environment)).map (readAt value valuePure environment)
        (readAt_measurable elementFirstOrder contextType resultType value valuePure environment)

namespace Family

/-- The latent's type. -/
abbrev latent (F : Family) : Ty := .list F.element

theorem latentFirstOrder (F : Family) : FirstOrder F.latent := .list F.elementFirstOrder

/-- A draw the family has read. -/
abbrev Read (F : Family) (context : Ctx) (ty : Ty) : Type :=
  DrawRead F.row F.block F.element context ty

/-- The statistic after a read draw. -/
def move (F : Family) {context : Ctx} {ty : Ty} (s : Val context F.stat) :
    F.Read context ty → Val context F.stat
  | .row r _ => F.extend s r
  | .block b _ => F.entry s b

end Family

end RePPL.Ag.Elimination
