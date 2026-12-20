module
public import RePPL.Api
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Surface
public import RePPL.Inference.Exact.Enumerate.Listed
public import RePPL.Inference.Exact.Enumerate.ListOps
public import RePPL.Inference.Exact.Enumerate.ListCarrier
public import RePPL.Inference.Exact.Enumerate.Superpose
public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Ch.Meaning.Rewrite
public import RePPL.Ch.Meaning.Fold.Kernel
public import RePPL.Ch.Meaning.Retry.WithinKernel
public import RePPL.Ch.Meaning.Safe.Promote
public import RePPL.Ch.Syntax.Walk
public import RePPL.Ch.Carrier.SpaceDecision
public import RePPL.Ch.Meaning.Safe.Equations
public import RePPL.Ch.Meaning.Safe.Values
public meta import RePPL.Ch.Surface.Program.View
public import RePPL.Distributions.Categorical.Law
public meta import RePPL.Meta.Kernel
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Tactic.ElabTerm
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.ElabTerm
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Environment
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Environment
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # The rows walk

`Rows.emit` walks a program and emits one function from a weight and an
accumulator to an accumulator: `⟦c⟧(w, acc)` puts `w` times the program's rows in
front of `acc`, so `measure ⟦c⟧(w, acc) = w · μ_c + measure acc`. A score only
multiplies `w`. A bind folds the source's rows `⟦c⟧(1, nil)` once, and at each row
calls the continuation at the row's outcome, the product of the weights and the
rows so far, so no continuation's rows are built and then copied.

The rows are never merged, so a table has one row per path and duplicates add
mass. The law is stated against `Carrier`, which offers a table's rows by nil,
cons and fold and reads them as a list, and asks nothing else of the type that
holds them. `listCarrier` is its instance at `Ty.list`.

A node with no rule, an impure value, a type with no table form, each refuses by
name, and the refusal reaches the caller in place of a table. -/

set_option autoImplicit false
set_option compiler.relaxedMetaCheck true

namespace RePPL.Inference.Exact.Enumerate.Walk

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type.Domain Ch.Syntax.Type Ch.Carrier.Lanes Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Ch.Syntax.FirstOrderDecision Ch.Meaning.Safe.FirstOrder Ch.Meaning.FirstOrder.Values Ch.Meaning Ch.Surface.Derived.Fold Ch.Meaning.Fold.Rule Ch.Meaning.Safe.Promote Probability.Measure Probability.Real Probability.Analysis
open Universe (letIn letIn_pure eval_letIn)
open RuntimeTable (Entries)

/-- Why a program has no table. -/
inductive Refusal where
  /-- This walk has no rule for the node. -/
  | outside (node : String)
  /-- A value the node reads is not pure. -/
  | impure (node : String)
  /-- A type the node binds has no first-order reading. -/
  | notFirstOrder (node : String) (ty : Ty)
  /-- A table's outcome is not a total type, so no row function exists. -/
  | notTotal (node : String) (ty : Ty)
  deriving Repr

variable (ops : ListOps.Carrier) {context : Ctx} {grade : Grade} {ty : Ty}

/-- The type of an emission: from a weight and the rows so far, to those rows
with the weighted program's rows in front. -/
abbrev Accum (ty : Ty) : Ty := .arrow (.real .nonneg) (.arrow (ops.Rows ty) (ops.Rows ty))

/-- `run` puts `w` times `μ` in front of any rows. -/
abbrev Adds (space : Space (ty.denote base)) (run : (Accum ops ty).denote base)
    (μ : Measure space) : Prop :=
  ∀ (weight : NNReal) (rows : (ops.Rows ty).denote base),
    RuntimeTable.measure space (ops.read (run weight rows)) =
      Measure.add (Measure.smul (ENNReal.finite weight) μ)
        (RuntimeTable.measure space (ops.read rows))

/-- Soundness certificate for finite runtime enumeration of a λCh program
`source : Code context grade ty`: states that `code : Val context (Accum ops ty)`
is a pure accumulator function taking an incoming weight `w` and an existing
row table `rows` and prepending `w` times `source`'s measure (preserving
multiplicities so emissions compose across binds, cases, and folds).

Requires `pure : Core.Pure code` and `sound`, providing a safe first-order
interpretation of `source` and the additive `Adds` measure identity at every
first-order environment and arbitrary pre-existing table.

Consumed by exact enumeration rules (`enumeratedMassAt`, `enumeratedBlockAt`,
`exactBlockWeighted`). Normally produced automatically by `Walk.tableOf`, or
supplied explicitly when extending enumeration to custom constructs. -/
@[api rules]
structure Emits (source : Code context grade ty) (code : Val context (Accum ops ty)) : Prop where
  /-- The emission is a pure value: it suspends no computation. -/
  pure : Core.Pure code
  /-- At every first-order environment the source has a meaning, and the table
  the emission builds adds that meaning, scaled by the incoming weight, to the
  table it was given. -/
  sound : ∀ (environment : FirstOrderContext context) (result : FirstOrder ty),
    ∃ meaning : FirstOrderInterpretation environment result source,
      ∀ input, Adds ops result.space (code.eval base pure input) (meaning.kernel input)

private theorem firstOrderContext_of_renaming {target : Ctx}
    (environment : FirstOrderContext target) :
    {source : Ctx} → Renaming source target → FirstOrderContext source
  | [], _ => .nil
  | _ :: _, rename =>
      .cons (environment.lookup (rename .head))
        (firstOrderContext_of_renaming environment (fun boundVar => rename (.tail boundVar)))

@[trust_claim] theorem Emits.rename {sourceContext targetContext : Ctx}
    {source : Code sourceContext grade ty} {code : Val sourceContext (Accum ops ty)}
    (emits : Emits ops source code) (rename : Renaming sourceContext targetContext) :
    Emits ops (source.rename rename) (code.rename rename) where
  pure := (Phrase.admitted_rename _ _).trans emits.pure
  sound environment result := by
    obtain ⟨meaning, law⟩ := emits.sound (firstOrderContext_of_renaming environment rename) result
    refine ⟨meaning.rename rename environment, fun input => ?_⟩
    have read := congrFun
      (Phrase.eval_rename base code rename ((Phrase.admitted_rename _ _).trans emits.pure)) input
    change Adds ops result.space
      ((code.rename rename).eval base ((Phrase.admitted_rename _ _).trans emits.pure) input)
      ((meaning.rename rename environment).kernel input)
    rw [read, FirstOrderInterpretation.kernel_rename meaning rename environment input]
    exact law _

@[trust_claim] theorem Emits.subst {sourceContext targetContext : Ctx}
    {source : Code sourceContext grade ty} {code : Val sourceContext (Accum ops ty)}
    (order : FirstOrderContext sourceContext) (emits : Emits ops source code)
    (substitution : Substitution sourceContext targetContext)
    (pure : ∀ {bound : Ty} (boundVar : Var sourceContext bound),
      Core.Pure (substitution boundVar)) :
    Emits ops (source.subst substitution) (code.subst substitution) where
  pure := Phrase.admitted_subst code (fun boundVar _ => pure boundVar) emits.pure
  sound environment result := by
    obtain ⟨meaning, law⟩ := emits.sound order result
    have images : ∀ {bound : Ty} (boundVar : Var sourceContext bound),
        Meaning.Safe (substitution boundVar) Set.univ :=
      fun boundVar => Meaning.Safe.of_pure (pure boundVar) _
    refine ⟨meaning.subst environment substitution images, fun input => ?_⟩
    have substitutedPure : Core.Pure (code.subst substitution) :=
      Phrase.admitted_subst code (fun boundVar _ => pure boundVar) emits.pure
    have read := Phrase.eval_subst base code substitution _ input
      (Substitution.agrees_eval base substitution pure input) emits.pure substitutedPure
    change Adds ops result.space
      ((code.subst substitution).eval base substitutedPure input)
      ((meaning.subst environment substitution images).kernel input)
    rw [read, FirstOrderInterpretation.kernel_subst_apply
      (meaning.subst environment substitution images) meaning pure images input]
    exact law _

@[trust_claim] theorem Emits.rewrite {source target : Code context grade ty}
    {code : Val context (Accum ops ty)}
    (emits : Emits ops source code) (law : Meaning.Rewrite.LawRefines source target) :
    Emits ops target code where
  pure := emits.pure
  sound environment result := by
    obtain ⟨sourceMeaning, sound⟩ := emits.sound environment result
    obtain ⟨targetMeaning, same⟩ := law.kernel sourceMeaning
    refine ⟨targetMeaning, fun input => ?_⟩
    rw [same]
    exact sound input

@[trust_claim] theorem Emits.of_body_lawRefines {first : Ty} {left right : Grade}
    {source : Code context left first} {body rewritten : Code (first :: context) right ty}
    {code : Val context (Accum ops ty)} {previous : Val (first :: context) (Accum ops ty)}
    (emits : Emits ops (.bind source rewritten) code)
    (order : FirstOrder first) (following : Emits ops body previous)
    (law : Meaning.Rewrite.LawRefines body rewritten) :
    Emits ops (.bind source body) code where
  pure := emits.pure
  sound environment result := by
    obtain ⟨emitted, sound⟩ := emits.sound environment result
    obtain ⟨continuation, _⟩ := following.sound (.cons order environment) result
    let original := (emitted.source (a := order)).bind continuation
    obtain ⟨_, same⟩ := (Meaning.Rewrite.bind_congr_lawRefines source law).kernel original
    refine ⟨original, fun input => ?_⟩
    rw [← same]
    exact sound input

theorem pure_cons_walk {bound : Ty} {parameters : Ctx}
    {arguments : Substitution (bound :: parameters) context}
    (head : Core.Pure (arguments .head))
    (tail : ∀ {ty : Ty} (boundVar : Var parameters ty), Core.Pure (arguments (.tail boundVar))) :
    ∀ {ty : Ty} (boundVar : Var (bound :: parameters) ty), Core.Pure (arguments boundVar)
  | _, .head => head
  | _, .tail boundVar => tail boundVar

/-- Whether every value of a substitution is pure. -/
def substPure? : (parameters : Ctx) → (arguments : Substitution parameters context) →
    Decidable (∀ {bound : Ty} (boundVar : Var parameters bound), Core.Pure (arguments boundVar))
  | [], _ => isTrue (fun boundVar => nomatch boundVar)
  | _ :: rest, arguments =>
      if head : Core.Pure (arguments .head) then
        match substPure? rest (fun boundVar => arguments (.tail boundVar)) with
        | isTrue tail => isTrue (pure_cons_walk head tail)
        | isFalse impure => isFalse (fun pure => impure (fun boundVar => pure (.tail boundVar)))
      else isFalse (fun pure => head (pure .head))

/-- An emission with its proof, or the reason there is none. -/
abbrev Result (source : Code context grade ty) : Type :=
  Except Refusal {code : Val context (Accum ops ty) // Emits ops source code}

/-- What a value gives the walk: at a thunk type, the emission of the value
forced; at a function type, what the function applied to an argument gives; and
nothing at any other type. -/
def Suspended {context : Ctx} : (ty : Ty) → Val context ty → Type
  | .thunk _ _, value => Result ops (Phrase.force value)
  | .arrow argument result, function =>
      (value : Val context argument) → Suspended result (Phrase.app function value)
  | _, _ => PUnit

/-- A value the walk does not read through: every force of it is refused. -/
def Suspended.refuse {context : Ctx} : (ty : Ty) → (value : Val context ty) → Suspended ops ty value
  | .thunk _ _, _ => .error (.outside "force")
  | .arrow _ result, _ => fun _ => Suspended.refuse result _
  | .unit, _ => PUnit.unit
  | .bool, _ => PUnit.unit
  | .nat, _ => PUnit.unit
  | .atom, _ => PUnit.unit
  | .real _, _ => PUnit.unit
  | .index _, _ => PUnit.unit
  | .product _ _, _ => PUnit.unit
  | .sum _ _, _ => PUnit.unit
  | .tensor _ _, _ => PUnit.unit
  | .data _ _ _, _ => PUnit.unit

/-- The walk's motive: code gives an emission, a value what `Suspended` gives
at its type, and arguments nothing. -/
abbrev Motive : (context : Ctx) → (judgment : Judgment) → Phrase context judgment → Type
  | _, .code _ _, source => Result ops source
  | _, .val ty, value => Suspended ops ty value
  | _, _, _ => PUnit

/-! ## Rows of a bind -/

/-- Every row of `next`, scaled by `weight`, in front of `rest`. -/
noncomputable def scaled {β : Type} (weight : NNReal) (next rest : List (β × NNReal)) :
    List (β × NNReal) :=
  next.foldr (fun row rows => (row.1, NNReal.mul weight row.2) :: rows) rest

theorem smul_zero {α : Type} {space : Space α} (factor : ENNReal) :
    Measure.smul factor (Measure.zero space) = Measure.zero space := by
  apply Measure.ext
  intro set measurable
  rw [Measure.smul_apply_measurable factor _ measurable, Measure.zero_apply, ENNReal.mul_zero]

theorem measure_scaled {β : Type} (space : Space β) (weight : NNReal)
    (next rest : List (β × NNReal)) :
    RuntimeTable.measure space (scaled weight next rest) =
      Measure.add (Measure.smul (ENNReal.finite weight) (RuntimeTable.measure space next))
        (RuntimeTable.measure space rest) := by
  induction next with
  | nil => exact ((congrArg (Measure.add · _) (smul_zero _)).trans (Measure.zero_add _)).symm
  | cons row others previous =>
      change Measure.add (Measure.smul (ENNReal.finite (NNReal.mul weight row.2)) (Measure.dirac space row.1))
        (RuntimeTable.measure space (scaled weight others rest)) =
        Measure.add (Measure.smul _ (Measure.add _ (RuntimeTable.measure space others))) _
      rw [previous, Measure.smul_add, Measure.add_assoc, ← ENNReal.finite_mul_finite,
        Measure.smul_smul]

/-- A fold of an accumulating body over rows adds the bind of the rows' measure
against the body's kernel. `scale` is what the fold does to a row's weight on the
way in, and `factor` is its value as a measure's scalar. -/
theorem measure_foldr_body {α β γ : Type} (read : γ → List (β × NNReal)) (source : Space α)
    (target : Space β) (kernel : Kernel source target) (body : α → NNReal → γ → γ)
    (law : ∀ value weight rest,
      RuntimeTable.measure target (read (body value weight rest)) =
        Measure.add (Measure.smul (ENNReal.finite weight) (kernel value))
          (RuntimeTable.measure target (read rest)))
    (scale : NNReal → NNReal) (factor : ENNReal)
    (scaling : ∀ weight, ENNReal.finite (scale weight) = ENNReal.mul factor (ENNReal.finite weight))
    (rows : List (α × NNReal)) (rest : γ) :
    RuntimeTable.measure target
        (read (rows.foldr (fun row sofar => body row.1 (scale row.2) sofar) rest)) =
      Measure.add (Measure.smul factor ((RuntimeTable.measure source rows).bind kernel))
        (RuntimeTable.measure target (read rest)) := by
  induction rows with
  | nil =>
      refine Eq.symm ?_
      change Measure.add (Measure.smul factor ((Measure.zero source).bind kernel)) _ = _
      rw [Measure.zero_bind, smul_zero, Measure.zero_add]
      rfl
  | cons row others previous =>
      change RuntimeTable.measure target
          (read (body row.1 (scale row.2) (others.foldr _ rest))) =
        Measure.add (Measure.smul factor ((Measure.add
          (Measure.smul (ENNReal.finite row.2) (Measure.dirac source row.1))
          (RuntimeTable.measure source others)).bind kernel)) _
      rw [law, previous, Measure.add_bind, Measure.smul_bind, Measure.dirac_bind, Measure.smul_add,
        Measure.add_assoc, scaling, Measure.smul_smul]

private theorem var_pure {head : Ctx} {bound : Ty} {variable' : Var head bound}
    (total : bound.total = true) : Core.Pure (.var variable' : Val head bound) := by
  simp [Core.Pure, Phrase.admitted, total]

/-- The rows an emission gives at weight one and no rows so far. -/
def startCode (code : Val context (Accum ops ty)) : Val context (ops.Rows ty) :=
  ch% code (1 : ℝ≥0) ops.nil

theorem startCode_pure {code : Val context (Accum ops ty)} (tyTotal : ty.total = true)
    (codePure : Core.Pure code) : Core.Pure (startCode ops code) := by
  have nilPure := ops.nil_pure (context := context) tyTotal
  simp only [Core.Pure] at codePure nilPure
  simp [startCode, Core.Pure, Phrase.admitted, codePure, nilPure]

theorem eval_startCode {code : Val context (Accum ops ty)} (tyTotal : ty.total = true)
    (codePure : Core.Pure code) (input : Env base context) :
    (startCode ops code).eval base (startCode_pure ops tyTotal codePure) input =
      code.eval base codePure input
        (LiteralForm.denote base (place := .top) (.real .nonneg) (⟨1, rfl⟩ : RatIn .nonneg))
        ops.empty := by
  simp only [startCode, phrase_eval, ops.eval_nil tyTotal]

/-- At weight one and no rows so far, an emission's rows are the measure. -/
@[trust_claim] theorem measure_start {space : Space (ty.denote base)} {μ : Measure space}
    {code : Val context (Accum ops ty)} (tyTotal : ty.total = true) (codePure : Core.Pure code)
    (input : Env base context) (adds : Adds ops space (code.eval base codePure input) μ) :
    RuntimeTable.measure space
        (ops.read ((startCode ops code).eval base (startCode_pure ops tyTotal codePure) input)) =
      μ := by
  rw [eval_startCode ops tyTotal codePure input, adds, ops.read_empty,
    show ENNReal.finite
        (LiteralForm.denote base (place := .top) (.real .nonneg) (⟨1, rfl⟩ : RatIn .nonneg)) =
      ENNReal.one
      from congrArg ENNReal.finite NNReal.ofRat_one,
    Measure.one_smul]
  exact Measure.add_zero _

/-- The emission of a bind: the source's rows folded once, calling the
continuation at each. The children are arguments, so neither is renamed and the
code is linear in the program. -/
def bindCode {first : Ty} (next : Val (first :: context) (Accum ops ty))
    (source : Val context (Accum ops first)) : Val context (Accum ops ty) :=
  ch% (fun (continuation : first → Accum ops ty) (sourceRows : Accum ops first)
      (weight : ℝ≥0) (rest : ops.Rows ty) =>
    ops.fold (fun row sofar => continuation row.1 (weight * row.2) sofar)
      rest (startCode ops sourceRows)) (fun value => next) source

theorem bindCode_pure {first : Ty} (firstTotal : first.total = true) (tyTotal : ty.total = true)
    {next : Val (first :: context) (Accum ops ty)} {source : Val context (Accum ops first)}
    (nextPure : Core.Pure next) (sourcePure : Core.Pure source) :
    Core.Pure (bindCode ops next source) := by
  have rowsTotal := ops.total tyTotal
  have firstRows := ops.total firstTotal
  have folded := ops.fold_pure
    (context := ops.Rows ty ::
      (.real .nonneg) ::
      Accum ops first ::
      .arrow first (Accum ops ty) ::
      context)
    (step := .lam (.lam (.app
      (.app (.app (.var (.tail (.tail (.tail (.tail (.tail .head)))))) (.fst (.var (.tail .head))))
        (.mul rfl (.var (.tail (.tail (.tail .head)))) (.snd (.var (.tail .head)))))
      (.var .head))))
    (start := .var .head) (rows := startCode ops (.var (.tail (.tail .head)))) firstTotal rowsTotal
    (by simp [Core.Pure, Phrase.admitted, total_reads, firstTotal, rowsTotal])
    (by simp [Core.Pure, Phrase.admitted, rowsTotal])
    (startCode_pure ops firstTotal (by simp [Core.Pure, Phrase.admitted, total_reads, firstRows]))
  simp only [Core.Pure] at nextPure sourcePure folded
  simp [bindCode, Core.Pure, Phrase.admitted, total_reads, firstTotal, rowsTotal, firstRows,
    nextPure, sourcePure, folded]

theorem eval_bindCode {first : Ty} (firstTotal : first.total = true) (tyTotal : ty.total = true)
    {next : Val (first :: context) (Accum ops ty)} {source : Val context (Accum ops first)}
    (nextPure : Core.Pure next) (sourcePure : Core.Pure source) (input : Env base context)
    (weight : NNReal) (rows : (ops.Rows ty).denote base) :
    (bindCode ops next source).eval base (bindCode_pure ops firstTotal tyTotal nextPure sourcePure)
        input weight rows =
      (ops.read
          ((startCode ops source).eval base (startCode_pure ops firstTotal sourcePure) input)).foldr
        (fun row sofar => next.eval base nextPure (row.1, input) (NNReal.mul weight row.2) sofar)
        rows := by
  have rowsTotal := ops.total tyTotal
  have firstRows := ops.total firstTotal
  simp only [bindCode, phrase_eval, Ty.share]
  refine (ops.eval_fold firstTotal rowsTotal
      (by simp [Core.Pure, Phrase.admitted, total_reads, firstTotal, rowsTotal])
      (by simp [Core.Pure, Phrase.admitted, rowsTotal])
      (startCode_pure ops firstTotal
        (by simp [Core.Pure, Phrase.admitted, total_reads, firstRows])) _).trans
    ?_
  rw [eval_startCode ops firstTotal (code := .var (.tail (.tail .head)))
      (var_pure (by simp [total_reads, firstRows])),
    eval_startCode ops firstTotal sourcePure input]
  simp only [phrase_eval, Var.get, BinaryOp.eval, Ty.share]
  rfl

/-! ## The rules -/

/-- A return is one row at the weight. -/
def retCode (value : Val context ty) : Val context (Accum ops ty) :=
  ch% (fun (result : ty) (weight : ℝ≥0) (rest : ops.Rows ty) =>
    ops.cons (result, weight) rest) value

@[trust_claim] theorem emits_ret {value : Val context ty} (tyTotal : ty.total = true)
    (pure : Core.Pure value) : Emits ops (.ret value) (retCode ops value) := by
  have rowsTotal := ops.total tyTotal
  have rowPure : Core.Pure (.pair (.var (.tail (.tail .head))) (.var (.tail .head)) : Val
    (ops.Rows ty :: (.real .nonneg) :: ty :: context) (.product ty (.real .nonneg))) := by
    simp [Core.Pure, Phrase.admitted, total_reads, tyTotal]
  have restPure : Core.Pure
      (.var .head : Val (ops.Rows ty :: (.real .nonneg) :: ty :: context) (ops.Rows ty)) := by
    simp [Core.Pure, Phrase.admitted, rowsTotal]
  have consed := ops.cons_pure tyTotal rowPure restPure
  have codePure : Core.Pure (retCode ops value) := by
    simp only [Core.Pure] at pure consed
    simp [retCode, Core.Pure, Phrase.admitted, total_reads, tyTotal, rowsTotal, pure, consed]
  refine ⟨codePure, fun environment result => ⟨.ret pure, fun input weight rows => ?_⟩⟩
  rw [FirstOrderInterpretation.kernel_ret_eval pure]
  simp only [retCode, phrase_eval, Ty.share]
  rw [ops.read_cons tyTotal rowPure restPure]
  simp only [phrase_eval, Var.get]
  rfl

/-- A score is one unit row at the weight times the score. -/
def scoreCode (score : Val context (.real .nonneg)) : Val context (Accum ops .unit) :=
  ch% (fun (likelihood : ℝ≥0) (weight : ℝ≥0) (rest : ops.Rows Unit) =>
    ops.cons ((), weight * likelihood) rest) score

@[trust_claim] theorem emits_score {weight : Val context (.real .nonneg)}
    (pure : Core.Pure weight) : Emits ops (.score weight) (scoreCode ops weight) := by
  have unitTotal : Ty.unit.total = true := rfl
  have rowsTotal := ops.total unitTotal
  have rowPure : Core.Pure (.pair .unit
    (.mul rfl (.var (.tail .head)) (.var (.tail (.tail .head)))) :
    Val (ops.Rows .unit :: (.real .nonneg) :: (.real .nonneg) :: context)
      (.product .unit (.real .nonneg))) := rfl
  have restPure : Core.Pure (.var .head : Val
    (ops.Rows .unit :: (.real .nonneg) :: (.real .nonneg) :: context) (ops.Rows .unit)) := by
    simp [Core.Pure, Phrase.admitted, rowsTotal]
  have consed := ops.cons_pure unitTotal rowPure restPure
  have codePure : Core.Pure (scoreCode ops weight) := by
    simp only [Core.Pure] at pure consed
    simp [scoreCode, Core.Pure, Phrase.admitted, total_reads, rowsTotal, pure, consed]
  refine ⟨codePure, fun environment result => ⟨.score pure, fun input outer rows => ?_⟩⟩
  rw [FirstOrderInterpretation.kernel_score_apply _ pure]
  simp only [scoreCode, phrase_eval, Ty.share]
  rw [ops.read_cons unitTotal rowPure restPure, Measure.smul_smul]
  rw [ENNReal.finite_mul_finite]
  simp only [phrase_eval, Var.get, BinaryOp.eval]
  rfl

/-- A failure's kernel is the zero measure. -/
theorem kernel_fail {environment : FirstOrderContext context} {result : FirstOrder ty}
    (meaning : FirstOrderInterpretation environment result (Code.fail : Code context .sfin ty))
    (input : Env base context) : meaning.kernel input = Measure.zero result.space := by
  rw [FirstOrderInterpretation.kernel_apply, lawMeasure_eq, fail_apply]
  change (Probability.QuasiBorel.SFinite.zero _).val.map _ _ = _
  rw [Probability.QuasiBorel.SFinite.zero_val]
  exact Measure.map_zero _ _

/-- A failure has no rows: its emission is the identity on the rows so far, at any
weight. -/
def failCode : Val context (Accum ops ty) := ch% fun weight rest => rest

@[trust_claim] theorem emits_fail (tyTotal : ty.total = true) :
    Emits ops (Code.fail : Code context .sfin ty) (failCode ops) := by
  have rowsTotal := ops.total tyTotal
  have codePure : Core.Pure (failCode ops : Val context (Accum ops ty)) := by
    simp [failCode, Core.Pure, Phrase.admitted, total_reads, rowsTotal]
  refine ⟨codePure, fun environment result => ⟨⟨Safe.fail⟩, fun input weight rows => ?_⟩⟩
  rw [kernel_fail, smul_zero, Measure.zero_add]
  simp only [failCode, phrase_eval, Var.get]

/-- A lifted program's emission is the program's. -/
@[trust_claim] theorem emits_lift {source : Code context .prob ty}
    {code : Val context (Accum ops ty)} (emits : Emits ops source code) :
    Emits ops source.lift code := by
  refine ⟨emits.pure, fun environment result => ?_⟩
  obtain ⟨meaning, law⟩ := emits.sound environment result
  exact ⟨meaning.lift,
    fun input weight rows => by
      rw [FirstOrderInterpretation.kernel_lift_apply]; exact law input weight rows⟩

/-- A bind's emission calls the continuation at each of the source's rows. -/
@[trust_claim] theorem emits_bind {first : Ty} {left right : Grade}
    {source : Code context left first} {body : Code (first :: context) right ty}
    {code : Val context (Accum ops first)} {next : Val (first :: context) (Accum ops ty)}
    (firstOrder : FirstOrder first) (tyTotal : ty.total = true)
    (sourceEmits : Emits ops source code) (bodyEmits : Emits ops body next) :
    Emits ops (.bind source body) (bindCode ops next code) := by
  have firstTotal := firstOrder.total
  refine ⟨bindCode_pure ops firstTotal tyTotal bodyEmits.pure sourceEmits.pure,
    fun environment result => ?_⟩
  obtain ⟨sourceMeaning, sourceLaw⟩ := sourceEmits.sound environment firstOrder
  obtain ⟨bodyMeaning, bodyLaw⟩ :=
    bodyEmits.sound (FirstOrderContext.cons firstOrder environment) result
  refine ⟨sourceMeaning.bind bodyMeaning, fun input weight rows => ?_⟩
  rw [FirstOrderInterpretation.kernel_bind sourceMeaning bodyMeaning,
    eval_bindCode ops firstTotal tyTotal bodyEmits.pure sourceEmits.pure]
  have folded := measure_foldr_body ops.read firstOrder.space result.space
    (bodyMeaning.kernel.precomp (fun value => (value, input))
      (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ input)))
    (fun value weight rest => next.eval base bodyEmits.pure (value, input) weight rest)
    (fun value weight rest => ?_) (NNReal.mul weight) (ENNReal.finite weight)
    (fun _ => (ENNReal.finite_mul_finite _ _).symm)
    (ops.read
      ((startCode ops code).eval base (startCode_pure ops firstTotal sourceEmits.pure) input))
    rows
  · rw [folded, measure_start ops firstTotal sourceEmits.pure input (sourceLaw input)]
  · exact (bodyLaw (value, input) weight rest).trans (by rw [Kernel.precomp_apply])

/-- A score before a continuation only multiplies the weight, with no row built. -/
def scoreBindCode (next : Val (.unit :: context) (Accum ops ty))
    (score : Val context (.real .nonneg)) : Val context (Accum ops ty) :=
  ch% (fun (continuation : Unit → Accum ops ty) (likelihood : ℝ≥0)
      (weight : ℝ≥0) (rest : ops.Rows ty) =>
    continuation () (weight * likelihood) rest) (fun scored => next) score

@[trust_claim] theorem emits_scoreBind {right : Grade} {score : Val context (.real .nonneg)}
    {body : Code (.unit :: context) right ty} {next : Val (.unit :: context) (Accum ops ty)}
    (tyTotal : ty.total = true) (pure : Core.Pure score) (bodyEmits : Emits ops body next) :
    Emits ops (.bind (.score score) body) (scoreBindCode ops next score) := by
  have rowsTotal := ops.total tyTotal
  have nextPure := bodyEmits.pure
  have codePure : Core.Pure (scoreBindCode ops next score) := by
    simp only [Core.Pure] at pure nextPure
    simp [scoreBindCode, Core.Pure, Phrase.admitted, total_reads, rowsTotal, pure, nextPure]
  refine ⟨codePure, fun environment result => ?_⟩
  obtain ⟨bodyMeaning, bodyLaw⟩ :=
    bodyEmits.sound (FirstOrderContext.cons FirstOrder.unit environment) result
  refine ⟨(FirstOrderInterpretation.score pure).bind bodyMeaning, fun input weight rows => ?_⟩
  rw [FirstOrderInterpretation.kernel_bind (FirstOrderInterpretation.score pure) bodyMeaning,
    FirstOrderInterpretation.kernel_score_apply _ pure, Measure.smul_bind, Measure.dirac_bind,
    Kernel.precomp_apply, Measure.smul_smul]
  rw [ENNReal.finite_mul_finite]
  simp only [scoreBindCode, phrase_eval, Var.get, BinaryOp.eval, Ty.share]
  exact bodyLaw ((), input) _ rows

def sumCasesCode {left right : Ty} (scrutinee : Val context (.sum left right))
    (first : Val (left :: context) (Accum ops ty))
    (second : Val (right :: context) (Accum ops ty)) : Val context (Accum ops ty) :=
  ch% (fun (leftBranch : left → Accum ops ty) (rightBranch : right → Accum ops ty)
      (choice : left ⊕ right) (weight : ℝ≥0) (rest : ops.Rows ty) =>
    match choice with
    | inl value => leftBranch value weight rest
    | inr value => rightBranch value weight rest)
    (fun value => first) (fun value => second) scrutinee

/-- A case split's emission is the selected branch's. -/
@[trust_claim] theorem emits_sumCases {left right : Ty} {scrutinee : Val context (.sum left right)}
    {first : Code (left :: context) grade ty} {second : Code (right :: context) grade ty}
    {firstCode : Val (left :: context) (Accum ops ty)}
    {secondCode : Val (right :: context) (Accum ops ty)} (leftOrder : FirstOrder left)
    (rightOrder : FirstOrder right) (tyTotal : ty.total = true) (pure : Core.Pure scrutinee)
    (firstEmits : Emits ops first firstCode) (secondEmits : Emits ops second secondCode) :
    Emits ops (.sumCases scrutinee first second)
      (sumCasesCode ops scrutinee firstCode secondCode) := by
  have rowsTotal := ops.total tyTotal
  have codePure : Core.Pure (sumCasesCode ops scrutinee firstCode secondCode) := by
    have firstPure := firstEmits.pure
    have secondPure := secondEmits.pure
    simp only [Core.Pure] at pure firstPure secondPure
    simp [sumCasesCode, Core.Pure, Phrase.admitted, total_reads, leftOrder.total, rightOrder.total,
      rowsTotal, pure, firstPure, secondPure]
  refine ⟨codePure, fun environment result => ?_⟩
  obtain ⟨firstMeaning, firstLaw⟩ :=
    firstEmits.sound (FirstOrderContext.cons leftOrder environment) result
  obtain ⟨secondMeaning, secondLaw⟩ :=
    secondEmits.sound (FirstOrderContext.cons rightOrder environment) result
  refine ⟨.sumCases leftOrder rightOrder pure firstMeaning secondMeaning, fun input => ?_⟩
  rw [FirstOrderInterpretation.kernel_sumCases_apply leftOrder rightOrder _ firstMeaning
      secondMeaning pure]
  simp only [sumCasesCode, phrase_eval, Var.get]
  cases scrutinee.eval base pure input with
  | inl value => exact firstLaw (value, input)
  | inr value => exact secondLaw (value, input)

def choicesCode {index : Ty} (finite : Superpose.Finite index)
    (run : Var context (.arrow index (Accum ops ty))) (weight : Var context (.real .nonneg))
    (rest : Var context (ops.Rows ty)) : List (index.denote base) → Val context (ops.Rows ty)
  | [] => .var rest
  | value :: others =>
      .app (.app (.app (.var run) (finite.quote value)) (.var weight))
        (choicesCode finite run weight rest others)

theorem choicesCode_pure {index : Ty} (finite : Superpose.Finite index)
    (indexTotal : index.total = true) (tyTotal : ty.total = true)
    {run : Var context (.arrow index (Accum ops ty))} {weight : Var context (.real .nonneg)}
    {rest : Var context (ops.Rows ty)} :
    (values : List (index.denote base)) → Core.Pure (choicesCode ops finite run weight rest values)
  | [] => var_pure (ops.total tyTotal)
  | value :: others => by
      have quoted := finite.quote_pure (context := context) value
      have previous := choicesCode_pure finite indexTotal tyTotal (run := run) (weight := weight)
        (rest := rest) others
      simp only [Core.Pure] at quoted previous
      simp [choicesCode, Core.Pure, Phrase.admitted, total_reads, indexTotal, ops.total tyTotal,
        quoted, previous]

theorem eval_choicesCode {index : Ty} (finite : Superpose.Finite index)
    (indexTotal : index.total = true) (tyTotal : ty.total = true)
    {run : Var context (.arrow index (Accum ops ty))} {weight : Var context (.real .nonneg)}
    {rest : Var context (ops.Rows ty)} (input : Env base context) :
    (values : List (index.denote base)) →
      (choicesCode ops finite run weight rest values).eval base
          (choicesCode_pure ops finite indexTotal tyTotal values) input =
        values.foldr (fun value rows => run.get base input value (weight.get base input) rows)
          (rest.get base input)
  | [] => by simp only [choicesCode, phrase_eval]; rfl
  | value :: others => by
      simp only [choicesCode, phrase_eval, finite.eval_quote,
          eval_choicesCode finite indexTotal tyTotal (run := run) (weight := weight) (rest := rest) input others] <;>
        rfl

def superposeCode {index : Ty} (finite : Superpose.Finite index)
    (next : Val (index :: context) (Accum ops ty)) : Val context (Accum ops ty) :=
  let gather : Val context (.arrow (.arrow index (Accum ops ty)) (Accum ops ty)) :=
    ch% fun run weight rest => choicesCode ops finite (.tail (.tail .head)) (.tail .head) .head finite.values
  .app gather (.lam next)

theorem superposeCode_pure {index : Ty} (finite : Superpose.Finite index)
    (indexTotal : index.total = true) (tyTotal : ty.total = true)
    {next : Val (index :: context) (Accum ops ty)} (nextPure : Core.Pure next) :
    Core.Pure (superposeCode ops finite next) := by
  have choices := choicesCode_pure ops finite indexTotal tyTotal
    (run := .tail (.tail (.head : Var (.arrow index (Accum ops ty) :: context) _)))
    (weight := .tail .head) (rest := .head) finite.values
  simp only [Core.Pure] at choices nextPure
  simp [superposeCode, Core.Pure, Phrase.admitted, total_reads, indexTotal, ops.total tyTotal,
    choices, nextPure]

theorem eval_superposeCode {index : Ty} (finite : Superpose.Finite index)
    (indexTotal : index.total = true) (tyTotal : ty.total = true)
    {next : Val (index :: context) (Accum ops ty)} (nextPure : Core.Pure next)
    (input : Env base context) (weight : NNReal) (rows : (ops.Rows ty).denote base) :
    (superposeCode ops finite next).eval base
        (superposeCode_pure ops finite indexTotal tyTotal nextPure) input weight rows =
      finite.values.foldr (fun value rest => next.eval base nextPure (value, input) weight rest)
        rows := by
  simp only [superposeCode, phrase_eval, Ty.share]
  rw [eval_choicesCode ops finite indexTotal tyTotal]
  rfl

theorem measure_foldr_choices {α β γ : Type} (read : γ → List (β × NNReal)) (target : Space β)
    (kernel : α → Measure target) (run : α → NNReal → γ → γ)
    (law : ∀ value weight rest,
      RuntimeTable.measure target (read (run value weight rest)) =
        Measure.add (Measure.smul (ENNReal.finite weight) (kernel value))
          (RuntimeTable.measure target (read rest)))
    (values : List α) (weight : NNReal) (rows : γ) :
    RuntimeTable.measure target
        (read (values.foldr (fun value rest => run value weight rest) rows)) =
      Measure.add (Measure.smul (ENNReal.finite weight) (Measure.listSum (values.map kernel)))
        (RuntimeTable.measure target (read rows)) := by
  induction values with
  | nil => exact ((congrArg (Measure.add · _) (smul_zero _)).trans (Measure.zero_add _)).symm
  | cons value others previous =>
      rw [List.foldr_cons, law, previous]
      change Measure.add _ (Measure.add _ _) = Measure.add (Measure.smul _ (Measure.add _ _)) _
      rw [Measure.smul_add, Measure.add_assoc]

@[trust_claim] theorem emits_superpose {index : Ty} (countable : Key index)
    (finite : Superpose.Finite index) {body : Code (index :: context) .sfin ty}
    {next : Val (index :: context) (Accum ops ty)} (tyTotal : ty.total = true)
    (bodyEmits : Emits ops body next) :
    Emits ops (.superpose countable body) (superposeCode ops finite next) := by
  refine ⟨superposeCode_pure ops finite countable.firstOrder.total tyTotal bodyEmits.pure,
    fun environment result => ?_⟩
  obtain ⟨bodyMeaning, bodyLaw⟩ :=
    bodyEmits.sound (FirstOrderContext.cons countable.firstOrder environment) result
  refine ⟨FirstOrderInterpretation.superpose countable bodyMeaning, fun input weight rows => ?_⟩
  rw [Superpose.kernel_finite countable finite _ bodyMeaning,
    eval_superposeCode ops finite countable.firstOrder.total tyTotal bodyEmits.pure]
  exact measure_foldr_choices ops.read result.space (fun value => bodyMeaning.kernel (value, input))
    (fun value => next.eval base bodyEmits.pure (value, input))
    (fun value => bodyLaw (value, input)) finite.values weight rows

/-! ## A categorical draw

The rows are the normalized shares, a row per lane, in front of the rows so far,
so the table's measure is the draw's law and not the weights scaled by their
total. At total zero the draw is uniform: the shares of the all-ones weights,
whose total is never zero. -/

section Categorical

variable {count : Nat}

/-- A row per lane, each at the weight times its share, in front of the rows at
`rest`. -/
def laneCode (rest : Var context (ops.Rows (.index [count]))) (weight : Var context (.real .nonneg))
    (share : Shape.Index [count] → Val context (.real .nonneg)) :
    List (Shape.Index [count]) → Val context (ops.Rows (.index [count]))
  | [] => .var rest
  | lane :: others =>
      let currentWeight := Phrase.var weight
      let coordinate := lane.1
      ops.cons (ch% ((coordinate : Fin [count]), currentWeight * share lane))
        (laneCode rest weight share others)

private theorem indexTotal : (Ty.index [count]).total = true := rfl

theorem laneCode_pure {rest : Var context (ops.Rows (.index [count]))}
    {weight : Var context (.real .nonneg)}
    {share : Shape.Index [count] → Val context (.real .nonneg)}
    (sharePure : ∀ lane, Core.Pure (share lane)) :
    (lanes : List (Shape.Index [count])) → Core.Pure (laneCode ops rest weight share lanes)
  | [] => by simp [laneCode, Core.Pure, Phrase.admitted, ops.total indexTotal]
  | lane :: others => by
      refine ops.cons_pure indexTotal ?_ (laneCode_pure sharePure others)
      have lanePure := sharePure lane
      simp only [Core.Pure] at lanePure
      simp [Core.Pure, Phrase.admitted, total_reads, lanePure]

theorem read_laneCode {rest : Var context (ops.Rows (.index [count]))}
    {weight : Var context (.real .nonneg)}
    {share : Shape.Index [count] → Val context (.real .nonneg)}
    (sharePure : ∀ lane, Core.Pure (share lane)) (input : Env base context) :
    (lanes : List (Shape.Index [count])) →
      ops.read ((laneCode ops rest weight share lanes).eval base (laneCode_pure ops sharePure lanes)
          input) =
        scaled (weight.get base input)
          (lanes.map fun lane => (lane, (share lane).eval base (sharePure lane) input))
          (ops.read (rest.get base input))
  | [] => by
      simp only [laneCode, phrase_eval]
      rfl
  | lane :: others => by
      have rowPure : Core.Pure (.pair (.literal (.index [count]) lane)
        (.mul rfl (.var weight) (share lane)) :
        Val context (.product (.index [count]) (.real .nonneg))) := by
        have lanePure := sharePure lane
        simp only [Core.Pure] at lanePure
        simp [Core.Pure, Phrase.admitted, total_reads, lanePure]
      refine (ops.read_cons indexTotal rowPure (laneCode_pure ops sharePure others) input).trans ?_
      rw [read_laneCode sharePure input others]
      simp only [phrase_eval, BinaryOp.eval]
      rfl

/-- A lane's share of the bound weights, beneath the bound nonzero total. -/
def shareCode (lane : Shape.Index [count]) :
    Val ((.real .nonzero) :: .tensor [count] (.real .nonneg) :: context) (.real .nonneg) :=
  let coordinate := lane.1
  ch% weights, total ⊢ toNNReal (toReal weights[coordinate] / total)

theorem shareCode_pure (lane : Shape.Index [count]) :
    Core.Pure (shareCode (context := context) lane) := by
  simp [shareCode, Core.Pure, Phrase.admitted, total_reads]
/-- A lane's share at the bound weights and their positive total. -/
theorem eval_shareCode (lane : Shape.Index [count]) (weights : Shape.Index [count] → NNReal)
    (input : Env base context) (total : NNReal)
    (nonzero : NNReal.toReal total ≠ Probability.Real.Construction.Dedekind.zero) :
    (shareCode lane).eval base (shareCode_pure lane)
        ((⟨NNReal.toReal total, nonzero⟩ : Subtype _), weights, input) =
      NNReal.div (weights lane) total := by
  simp only [shareCode, phrase_eval]
  show NNReal.ofReal (Probability.Real.Construction.Dedekind.div (NNReal.toReal (weights lane))
      (NNReal.toReal total)) = _
  rw [← NNReal.toReal_div]
  exact NNReal.ofReal_toReal _

/-- The rows of the bound weights in front of the rows at `rest`: a row per lane
at the weight times its share, or `fallback` at total zero. -/
def sharesCode [NeZero count] (rest : Var context (ops.Rows (.index [count])))
    (weight : Var context (.real .nonneg))
    (fallback : Val (.unit :: .tensor [count] (.real .nonneg) :: context)
      (ops.Rows (.index [count]))) :
    Val (.tensor [count] (.real .nonneg) :: context) (ops.Rows (.index [count])) :=
  ch% weights ⊢ match toNonzero? (toReal (sum weights)) with
    | inl absent => fallback
    | inr total => laneCode ops (.tail (.tail rest)) (.tail (.tail weight)) shareCode (indexLanes count).list

theorem sharesCode_pure [NeZero count] {rest : Var context (ops.Rows (.index [count]))}
    {weight : Var context (.real .nonneg)}
    {fallback : Val (.unit :: .tensor [count] (.real .nonneg) :: context)
      (ops.Rows (.index [count]))}
    (fallbackPure : Core.Pure fallback) : Core.Pure (sharesCode ops rest weight fallback) := by
  have rowsPure := laneCode_pure ops (rest := .tail (.tail rest)) (weight := .tail (.tail weight))
    (shareCode_pure (context := context)) (indexLanes count).list
  simp only [Core.Pure] at fallbackPure rowsPure
  simp [sharesCode, Core.Pure, Phrase.admitted, total_reads, fallbackPure, rowsPure]

/-- The code's reduction of the weights is the draw's total. -/
theorem fold_laneTotal [NeZero count] (weights : Shape.Index [count] → NNReal) :
    Shape.fold NNReal.add ((Probability.Real.NNReal.ofRat 0 (by decide))) weights =
      laneTotal count weights := by
  suffices law : ∀ lanes : List (Shape.Index [count]),
      lanes.foldr (fun index total => NNReal.add (weights index) total) ((Probability.Real.NNReal.ofRat 0 (by decide))) =
        NNReal.additiveLaws.listSum (lanes.map weights) from law _
  intro lanes
  induction lanes with
  | nil => exact NNReal.ofRat_zero
  | cons lane rest previous => exact congrArg (NNReal.add (weights lane)) previous

/-- The test the rows branch on reads the draw's total. -/
theorem eval_totalTest [NeZero count] (weights : Shape.Index [count] → NNReal)
    (input : Env base context) (pure) :
    (.classify .nonzero (.widen (e := .all) rfl (.reduce .sum (.real .nonneg rfl) (.var .head))) :
          Val (.tensor [count] (.real .nonneg) :: context) (.sum .unit (.real .nonzero))).eval
        base pure (weights, input) = base.classify .nonzero (laneTotal count weights).val := by
  simp only [phrase_eval, Var.get]
  exact congrArg (fun total => base.classify .nonzero total.val) (fold_laneTotal weights)

theorem read_sharesCode_positive [NeZero count] {rest : Var context (ops.Rows (.index [count]))}
    {weight : Var context (.real .nonneg)}
    {fallback : Val (.unit :: .tensor [count] (.real .nonneg) :: context)
      (ops.Rows (.index [count]))}
    (fallbackPure : Core.Pure fallback) (weights : Shape.Index [count] → NNReal)
    (input : Env base context) (positive : laneTotal count weights ≠ NNReal.zero) :
    ops.read ((sharesCode ops rest weight fallback).eval base (sharesCode_pure ops fallbackPure)
        (weights, input)) =
      scaled (weight.get base input)
        ((indexLanes count).list.map fun lane =>
          (lane, NNReal.div (weights lane) (laneTotal count weights)))
        (ops.read (rest.get base input)) := by
  have nonzero : NNReal.toReal (laneTotal count weights) ≠
      Probability.Real.Construction.Dedekind.zero := NNReal.toReal_ne_zero positive
  have classified : base.classify .nonzero (laneTotal count weights).val =
      .inr ⟨NNReal.toReal (laneTotal count weights), nonzero⟩ :=
    classify_of_holds (holds := (· ≠ Probability.Real.Construction.Dedekind.zero)) nonzero
  simp only [sharesCode, phrase_eval, eval_totalTest, classified]
  refine (read_laneCode ops shareCode_pure _ _).trans ?_
  refine congrArg (scaled _ · _) (List.map_congr_left fun lane _ => ?_)
  exact congrArg (Prod.mk lane) (eval_shareCode lane weights input _ nonzero)

theorem eval_sharesCode_zero [NeZero count] {rest : Var context (ops.Rows (.index [count]))}
    {weight : Var context (.real .nonneg)}
    {fallback : Val (.unit :: .tensor [count] (.real .nonneg) :: context)
      (ops.Rows (.index [count]))}
    (fallbackPure : Core.Pure fallback) (weights : Shape.Index [count] → NNReal)
    (input : Env base context) (zero : laneTotal count weights = NNReal.zero) :
    (sharesCode ops rest weight fallback).eval base (sharesCode_pure ops fallbackPure)
        (weights, input) = fallback.eval base fallbackPure ((), weights, input) := by
  have classified : base.classify .nonzero (laneTotal count weights).val = .inl () :=
    classify_of_not_holds (holds := (· ≠ Probability.Real.Construction.Dedekind.zero))
      fun nonzero => nonzero (by rw [zero]; exact NNReal.toReal_zero)
  simp only [sharesCode, phrase_eval, eval_totalTest, classified]

/-- The shares' table is the categorical law of the weights. -/
theorem measure_shares [NeZero count] (weights : Shape.Index [count] → NNReal) :
    RuntimeTable.measure (Space.discrete _)
        ((indexLanes count).list.map fun lane =>
          (lane, NNReal.div (weights lane) (laneTotal count weights))) =
      categorical (indexLanes count).list weights := by
  unfold RuntimeTable.measure
  rw [List.map_map]
  rfl

/-- The draw at total zero, in front of the rows at `rest`: the shares of the
all-ones weights. Their total is never zero, so the inner fallback is not reached. -/
def uniformCode [NeZero count] (rest : Var context (ops.Rows (.index [count])))
    (weight : Var context (.real .nonneg)) :
    Val (.unit :: .tensor [count] (.real .nonneg) :: context) (ops.Rows (.index [count])) :=
  let fallback : Val
      (.unit ::
        .tensor [count] (.real .nonneg) ::
        .unit ::
        .tensor [count] (.real .nonneg) ::
        context)
      (ops.Rows (.index [count])) := .var (.tail (.tail (.tail (.tail rest))))
  ch% let weights := tabulate fun (lane : Fin [count]) => (1 : ℝ≥0)
      sharesCode ops (.tail (.tail rest)) (.tail (.tail weight)) fallback

/-- The emission of a categorical draw. -/
def categoricalCode [NeZero count] (weights : Val context (.tensor [count] (.real .nonneg))) :
    Val context (Accum ops (.index [count])) :=
  let build : Val context (.arrow (.tensor [count] (.real .nonneg)) (Accum ops (.index [count]))) :=
    ch% fun weights weight rest =>
      let selectedWeights := weights
      sharesCode ops (count := count) .head (.tail .head)
        (uniformCode ops (count := count) .head (.tail .head))
  ch% build weights

private theorem ones_pure :
    Core.Pure
      (.tabulate ((.rat .nonneg ⟨1, rfl⟩)) : Val context (.tensor [count] (.real .nonneg))) :=
  rfl

theorem uniformCode_pure [NeZero count] {rest : Var context (ops.Rows (.index [count]))}
    {weight : Var context (.real .nonneg)} : Core.Pure (uniformCode ops rest weight) := by
  have rowsTotal := ops.total (indexTotal (count := count))
  exact letIn_pure rfl rowsTotal ones_pure
    (sharesCode_pure ops (by simp [Core.Pure, Phrase.admitted, rowsTotal]))

/-- The all-ones weights have a positive total: there is a lane. -/
private theorem ones_total [NeZero count] :
    laneTotal count (fun _ =>
        (LiteralForm.denote base (place := .top) (.real .nonneg) (⟨1, rfl⟩ : RatIn .nonneg))) ≠
      NNReal.zero := by
  unfold laneTotal
  cases listed : (indexLanes count).list with
  | nil => exact absurd listed (indexLanes count).nonempty
  | cons _ _ =>
      intro total
      exact NNReal.one_ne_zero (NNReal.ofRat_one.symm.trans (NNReal.add_eq_zero_iff.mp total).1)

/-- The emission puts the weight times the draw's law in front of the rows. -/
@[trust_claim] theorem emits_categorical [NeZero count]
    {weights : Val context (.tensor [count] (.real .nonneg))} (pure : Core.Pure weights) :
    Emits ops (Distributions.Categorical.Code.code count weights)
      (categoricalCode ops weights) := by
  have rowsTotal := ops.total (indexTotal (count := count))
  have sharesPure := sharesCode_pure ops
    (context := ops.Rows (.index [count]) ::
      (.real .nonneg) ::
      .tensor [count] (.real .nonneg) ::
      context)
    (rest := .head) (weight := .tail .head) (fallback := uniformCode ops .head (.tail .head))
    (uniformCode_pure ops)
  have bodyPure := letIn_pure (bound := .tensor [count] (.real .nonneg))
    (value := .var (.tail (.tail .head))) rfl rowsTotal (by rfl) sharesPure
  have codePure : Core.Pure (categoricalCode ops weights) := by
    have sharesAdmitted := sharesPure
    simp only [Core.Pure] at pure sharesAdmitted
    simp [categoricalCode, Core.Pure, Phrase.admitted, total_reads, rowsTotal, pure, sharesAdmitted]
  refine ⟨codePure,
    fun environment result =>
      ⟨⟨Distributions.Categorical.Law.code_safe (Safe.of_pure pure _)⟩,
        fun input weight rows => ?_⟩⟩
  rw [Distributions.Categorical.Law.code_reading pure _ input]
  simp only [categoricalCode, phrase_eval, Var.get, Ty.share]
  by_cases zero : laneTotal count (weights.eval base pure input) = NNReal.zero
  · rw [eval_sharesCode_zero ops (uniformCode_pure ops) _ _ zero, laneDraw_zero _ _ zero]
    simp only [uniformCode, phrase_eval, Ty.share]
    rw [read_sharesCode_positive ops (var_pure rowsTotal)
        (fun _ =>
          (LiteralForm.denote base (place := .top) (.real .nonneg) (⟨1, rfl⟩ : RatIn .nonneg)))
        _ ones_total,
      measure_scaled]
    simp only [Var.get]
    refine congrArg (fun law => Measure.add (Measure.smul _ law) _) ?_
    exact (measure_shares fun _ =>
        (LiteralForm.denote base (place := .top) (.real .nonneg) (⟨1, rfl⟩ : RatIn .nonneg))).trans
      (congrArg _ (funext fun _ => NNReal.ofRat_one))
  · rw [read_sharesCode_positive ops (uniformCode_pure ops) _ _ zero, measure_scaled,
      laneDraw_positive _ _ zero]
    simp only [Var.get]
    exact congrArg (fun law => Measure.add (Measure.smul _ law) _) (measure_shares _)

end Categorical

/-! ## Folds

A fold's rows after each element are the accumulator of the next, so the fold
holds rows and no functions. `listFold` runs from the list's end, so the elements
are reversed first: `List.foldr f z xs.reverse` is the left fold the kernel is. -/

section Folds

variable {element state : Ty}

/-- One element in front of the list so far. -/
def appendStep : Val context (.arrow element (.arrow (.list element) (.list element))) :=
  ch% fun head tail => head :: tail

/-- One element appended behind the reversal of those after it. -/
def reverseStep : Val context (.arrow element (.arrow (.list element) (.list element))) :=
  ch% fun head tail => foldr appendStep (head :: []) tail

/-- The elements in reverse order, each appended behind the reversal of those
after it. This is quadratic in the list's length, and the list is the cell's. -/
def reversedCode (values : Val context (.list element)) : Val context (.list element) :=
  ch% foldr reverseStep [] values

private theorem list_total (elementTotal : element.total = true) :
    (Ty.list element).total = true := by
  simp [Ty.total_step, Fields.total_step, FieldList.total_step, elementTotal]

theorem appendStep_pure (elementTotal : element.total = true) :
    Core.Pure (appendStep (element := element) (context := context)) := by
  have consed : Core.Pure (.listCons (.var (.tail .head)) (.var .head) : Val
    (.list element :: element :: context) (.list element)) :=
    Surface.Derived.List.consValue_pure (var_pure elementTotal) (var_pure (list_total elementTotal))
  simp only [Core.Pure] at consed ⊢
  simp [appendStep, Phrase.admitted, Ty.total_step, Fields.total_step, FieldList.total_step,
    elementTotal, consed]

private theorem single_pure (elementTotal : element.total = true) :
    Core.Pure (.listCons (.var (.tail .head)) .listNil : Val (.list element :: element :: context)
      (.list element)) :=
  Surface.Derived.List.consValue_pure (var_pure elementTotal)
    (Surface.Derived.List.nilValue_pure elementTotal)

private theorem reverseFold_pure (elementTotal : element.total = true) :
    Core.Pure (.listFold appendStep (.listCons (.var (.tail .head)) .listNil) (.var .head) : Val
      (.list element :: element :: context) (.list element)) :=
  Surface.Derived.List.foldValue_pure (appendStep_pure elementTotal) (single_pure elementTotal)
    (var_pure (list_total elementTotal))

theorem reverseStep_pure (elementTotal : element.total = true) :
    Core.Pure (reverseStep (element := element) (context := context)) := by
  have folded := reverseFold_pure (context := context) elementTotal
  simp only [Core.Pure] at folded ⊢
  simp [reverseStep, Phrase.admitted, Ty.total_step, Fields.total_step, FieldList.total_step,
    elementTotal, folded]

theorem reversedCode_pure (elementTotal : element.total = true)
    {values : Val context (.list element)} (valuesPure : Core.Pure values) :
    Core.Pure (reversedCode values) :=
  Surface.Derived.List.foldValue_pure (reverseStep_pure elementTotal)
    (Surface.Derived.List.nilValue_pure elementTotal) valuesPure

private theorem eval_appendStep (elementTotal : element.total = true) (input : Env base context)
    (value : element.denote base) (rest : (Ty.list element).denote base) :
    (appendStep (element := element)).eval base (appendStep_pure elementTotal) input value rest =
      Surface.Derived.ListLaw.denoteEncode base element
        (value :: Surface.Derived.ListLaw.denoteDecode base element rest) := by
  simp only [appendStep, phrase_eval]
  exact (Surface.Derived.ListLaw.eval_consValue base _ _).trans
    (by simp only [phrase_eval, Var.get, Ty.share])

private theorem eval_reverseStep (elementTotal : element.total = true) (input : Env base context)
    (value : element.denote base) (rest : (Ty.list element).denote base) :
    Surface.Derived.ListLaw.denoteDecode base element
        ((reverseStep (element := element)).eval base (reverseStep_pure elementTotal) input value
          rest) = Surface.Derived.ListLaw.denoteDecode base element rest ++ [value] := by
  simp only [reverseStep, phrase_eval]
  refine (congrArg (Surface.Derived.ListLaw.denoteDecode base element)
      (Surface.Derived.ListLaw.eval_foldValue base (appendStep_pure elementTotal)
        (single_pure elementTotal) (var_pure (list_total elementTotal)) (rest, value, input))).trans
    ?_
  simp only [phrase_eval, Var.get]
  induction Surface.Derived.ListLaw.denoteDecode base element rest with
  | nil =>
      rw [List.foldr_nil, Surface.Derived.ListLaw.eval_consValue base _ _]
      simp only [phrase_eval, Var.get, Surface.Derived.ListLaw.eval_nilValue,
        Surface.Derived.ListLaw.denoteDecode_encode]
      rfl
  | cons head tail previous =>
      rw [List.foldr_cons, eval_appendStep elementTotal,
        Surface.Derived.ListLaw.denoteDecode_encode, previous]
      rfl

theorem eval_reversedCode (elementTotal : element.total = true)
    {values : Val context (.list element)} (valuesPure : Core.Pure values)
    (input : Env base context) :
    Surface.Derived.ListLaw.denoteDecode base element
        ((reversedCode values).eval base (reversedCode_pure elementTotal valuesPure) input) =
      (Surface.Derived.ListLaw.denoteDecode base element
        (values.eval base valuesPure input)).reverse := by
  refine (congrArg (Surface.Derived.ListLaw.denoteDecode base element)
      (Surface.Derived.ListLaw.eval_foldValue base (reverseStep_pure elementTotal)
        (Surface.Derived.List.nilValue_pure elementTotal) valuesPure input)).trans
    ?_
  rw [Surface.Derived.ListLaw.eval_nilValue]
  induction Surface.Derived.ListLaw.denoteDecode base element (values.eval base valuesPure input) with
  | nil => exact Surface.Derived.ListLaw.denoteDecode_encode base element []
  | cons head tail previous =>
      rw [List.foldr_cons, eval_reverseStep elementTotal, previous, List.reverse_cons]

/-- Each row at the outer weight in front of the rows so far. -/
def prependStep (weight : Var context (.real .nonneg)) :
    Val context
      (.arrow (.product state (.real .nonneg)) (.arrow (ops.Rows state) (ops.Rows state))) :=
  let outerWeight : Val (ops.Rows state :: .product state (.real .nonneg) :: context)
      (.real .nonneg) := .var (.tail (.tail weight))
  ch% fun row rest => ops.cons (row.1, outerWeight * row.2) rest

theorem prependStep_pure (stateTotal : state.total = true) {weight : Var context (.real .nonneg)} :
    Core.Pure (prependStep (state := state) ops weight) := by
  have rowsTotal := ops.total stateTotal
  have consed :=
    ops.cons_pure (context := ops.Rows state :: .product state (.real .nonneg) :: context)
      stateTotal
      (row := .pair (.fst (.var (.tail .head)))
        (.mul rfl (.var (.tail (.tail weight))) (.snd (.var (.tail .head)))))
      (rest := .var .head)
      (by simp [Core.Pure, Phrase.admitted, total_reads, stateTotal])
      (by simp [Core.Pure, Phrase.admitted, rowsTotal])
  simp only [Core.Pure] at consed
  simp [prependStep, Core.Pure, Phrase.admitted, total_reads, stateTotal, rowsTotal, consed]

theorem read_prependStep (stateTotal : state.total = true) {weight : Var context (.real .nonneg)}
    (input : Env base context) (row : state.denote base × NNReal)
    (rest : (ops.Rows state).denote base) :
    ops.read ((prependStep ops weight).eval base (prependStep_pure ops stateTotal) input row rest) =
      (row.1, NNReal.mul (weight.get base input) row.2) :: ops.read rest := by
  have rowsTotal := ops.total stateTotal
  simp only [prependStep, phrase_eval, Ty.share]
  refine (ops.read_cons stateTotal
      (by simp [Core.Pure, Phrase.admitted, total_reads, stateTotal])
      (by simp [Core.Pure, Phrase.admitted, rowsTotal]) _).trans
    ?_
  simp only [phrase_eval, Var.get, BinaryOp.eval]
  rfl

theorem read_foldr_prepend (stateTotal : state.total = true) {weight : Var context (.real .nonneg)}
    (input : Env base context) (rows : List (state.denote base × NNReal))
    (rest : (ops.Rows state).denote base) :
    ops.read (rows.foldr
        ((prependStep ops weight).eval base (prependStep_pure ops stateTotal) input) rest) =
      scaled (weight.get base input) rows (ops.read rest) := by
  induction rows with
  | nil => rfl
  | cons row others previous =>
      rw [List.foldr_cons, read_prependStep ops stateTotal, previous]
      rfl

/-- One row of the rows so far advanced by one element: the step's emission at
the row's outcome and weight, in front of the rows so far of this pass. -/
def runStep (run : Var context (.arrow state (.arrow element (Accum ops state))))
    (value : Var context element) :
    Val context
      (.arrow (.product state (.real .nonneg)) (.arrow (ops.Rows state) (ops.Rows state))) :=
  let runFunction : Val (ops.Rows state :: .product state (.real .nonneg) :: context)
      (.arrow state (.arrow element (Accum ops state))) := .var (.tail (.tail run))
  let entry : Val (ops.Rows state :: .product state (.real .nonneg) :: context) element :=
    .var (.tail (.tail value))
  ch% fun row rest => runFunction row.1 entry row.2 rest

theorem runStep_pure (elementTotal : element.total = true) (stateTotal : state.total = true)
    {run : Var context (.arrow state (.arrow element (Accum ops state)))}
    {value : Var context element} : Core.Pure (runStep ops run value) := by
  have rowsTotal := ops.total stateTotal
  simp [runStep, Core.Pure, Phrase.admitted, total_reads, stateTotal, elementTotal, rowsTotal]

/-- The rows so far advanced by one element, tidied by the carrier. -/
def advanceStep (run : Var context (.arrow state (.arrow element (Accum ops state)))) :
    Val context (.arrow element (.arrow (ops.Rows state) (ops.Rows state))) :=
  let step : Val (ops.Rows state :: element :: context)
      (.arrow (.product state (.real .nonneg)) (.arrow (ops.Rows state) (ops.Rows state))) :=
    runStep ops (.tail (.tail run)) (.tail .head)
  let tidied : Val (ops.Rows state :: element :: context) (ops.Rows state) :=
    ops.tidy (ops.fold step ops.nil (.var .head))
  ch% fun entry rows => tidied

theorem advanceStep_pure (elementTotal : element.total = true) (stateTotal : state.total = true)
    {run : Var context (.arrow state (.arrow element (Accum ops state)))} :
    Core.Pure (advanceStep ops run) := by
  have rowsTotal := ops.total stateTotal
  have folded := ops.tidy_pure stateTotal (ops.fold_pure stateTotal rowsTotal
    (runStep_pure ops elementTotal stateTotal (context := ops.Rows state :: element :: context)
      (run := .tail (.tail run)) (value := .tail .head))
    (ops.nil_pure stateTotal) (var_pure (variable' := .head) rowsTotal))
  simp only [Core.Pure] at folded
  simp [advanceStep, Core.Pure, Phrase.admitted, total_reads, elementTotal, rowsTotal, folded]

theorem eval_advanceStep (elementTotal : element.total = true) (stateTotal : state.total = true)
    {run : Var context (.arrow state (.arrow element (Accum ops state)))} (input : Env base context)
    (value : element.denote base) (sofar : (ops.Rows state).denote base) :
    (advanceStep ops run).eval base (advanceStep_pure ops elementTotal stateTotal) input value
        sofar =
      ops.tidied ((ops.read sofar).foldr
        (fun row rest => run.get base input row.1 value row.2 rest) ops.empty) := by
  have rowsTotal := ops.total stateTotal
  have foldedPure := ops.fold_pure stateTotal rowsTotal
    (runStep_pure ops elementTotal stateTotal (context := ops.Rows state :: element :: context)
      (run := .tail (.tail run)) (value := .tail .head))
    (ops.nil_pure stateTotal) (var_pure (variable' := .head) rowsTotal)
  simp only [advanceStep, phrase_eval, Ty.share]
  refine (ops.eval_tidy stateTotal foldedPure _).trans (congrArg ops.tidied ?_)
  refine (ops.eval_fold stateTotal rowsTotal (runStep_pure ops elementTotal stateTotal)
      (ops.nil_pure stateTotal) (var_pure rowsTotal) _).trans
    ?_
  simp only [runStep, phrase_eval, Var.get, Ty.share, ops.eval_nil stateTotal]
  rfl

/-- The rows after the whole list, as the fold's emission computes them. -/
def foldRowsCode (run : Var context (.arrow state (.arrow element (Accum ops state))))
    (start : Var context (Accum ops state)) (values : Var context (.list element)) :
    Val context (ops.Rows state) :=
  let initial := Phrase.var start
  let elements := Phrase.var values
  ch% foldr (advanceStep ops run) (startCode ops initial) (reversedCode elements)

theorem foldRowsCode_pure (elementTotal : element.total = true) (stateTotal : state.total = true)
    {run : Var context (.arrow state (.arrow element (Accum ops state)))}
    {start : Var context (Accum ops state)} {values : Var context (.list element)} :
    Core.Pure (foldRowsCode ops run start values) := by
  have rowsTotal := ops.total stateTotal
  have advance := advanceStep_pure ops elementTotal stateTotal (run := run)
  have first :=
    startCode_pure ops stateTotal (code := .var start) (var_pure (by simp [total_reads, rowsTotal]))
  have reversed := reversedCode_pure elementTotal (values := .var values)
    (var_pure (by simp [total_reads, elementTotal]))
  exact Surface.Derived.List.foldValue_pure advance first reversed

/-- The emission of a fold: the step's emission is compiled once, as a function
of the state and the element, the rows after each element are the accumulator of
the next, and the last rows go in front of the rows so far at the outer weight.
The children are arguments, so none is renamed and the code does not grow with
the list. -/
def foldCode (next : Val (element :: state :: context) (Accum ops state))
    (start : Val context (Accum ops state)) (values : Val context (.list element)) :
    Val context (Accum ops state) :=
  let assemble : Val context
      (.arrow (.arrow state (.arrow element (Accum ops state)))
        (.arrow (Accum ops state) (.arrow (.list element) (Accum ops state)))) :=
    ch% fun run initial elements weight rest =>
      ops.fold (prependStep ops weight) rest (foldRowsCode ops run initial elements)
  ch% assemble (fun state element => next) start values

/-- The rows after the whole list, as the code computes them. -/
noncomputable def lastRows {α γ : Type} (read : γ → List (state.denote base × NNReal)) (nil : γ)
    (run : state.denote base → α → NNReal → γ → γ) (tidy : γ → γ) (values : List α) (start : γ) :
    γ :=
  values.foldl
    (fun sofar value =>
      tidy ((read sofar).foldr (fun row rest => run row.1 value row.2 rest) nil)) start

/-- The rows after a fold are the bind of the first rows against the ordered
kernel of the step. -/
theorem measure_lastRows {α γ : Type} (read : γ → List (state.denote base × NNReal)) (nil : γ)
    (space : Space (state.denote base)) (readNil : read nil = [])
    (run : state.denote base → α → NNReal → γ → γ) (kernel : α → Kernel space space)
    (law : ∀ value point weight rest,
      RuntimeTable.measure space (read (run point value weight rest)) =
        Measure.add (Measure.smul (ENNReal.finite weight) (kernel value point))
          (RuntimeTable.measure space (read rest)))
    (tidy : γ → γ)
    (tidied : ∀ rows, RuntimeTable.measure space (read (tidy rows)) =
      RuntimeTable.measure space (read rows))
    (values : List α) (start : γ) :
    RuntimeTable.measure space (read (lastRows read nil run tidy values start)) =
      (RuntimeTable.measure space (read start)).bind (Kernel.foldList kernel values) := by
  induction values generalizing start with
  | nil =>
      rw [Kernel.foldList_nil, Measure.bind_deterministic, Measure.map_id]
      rfl
  | cons value others previous =>
      change RuntimeTable.measure space (read (lastRows read nil run tidy others
        (tidy ((read start).foldr (fun row rest => run row.1 value row.2 rest) nil)))) = _
      rw [previous, tidied]
      have advanced := measure_foldr_body read space space (kernel value)
        (fun point weight rest => run point value weight rest)
        (fun point weight rest => law value point weight rest) id ENNReal.one
        (fun weight => (ENNReal.one_mul _).symm) (read start) nil
      simp only [id] at advanced
      rw [advanced, readNil, Measure.one_smul]
      change (Measure.add _ (Measure.zero space)).bind _ = _
      rw [Measure.add_zero, Kernel.foldList_cons, Measure.bind_assoc]

theorem foldCode_pure (elementTotal : element.total = true) (stateTotal : state.total = true)
    {next : Val (element :: state :: context) (Accum ops state)}
    {start : Val context (Accum ops state)} {values : Val context (.list element)}
    (nextPure : Core.Pure next) (startPure : Core.Pure start) (valuesPure : Core.Pure values) :
    Core.Pure (foldCode ops next start values) := by
  have rowsTotal := ops.total stateTotal
  have folded := ops.fold_pure
    (context := ops.Rows state ::
      (.real .nonneg) ::
      .list element ::
      Accum ops state ::
      .arrow state (.arrow element (Accum ops state)) ::
      context)
    stateTotal rowsTotal (prependStep_pure ops stateTotal (weight := .tail .head))
    (var_pure (variable' := .head) rowsTotal)
    (foldRowsCode_pure ops elementTotal stateTotal (run := .tail (.tail (.tail (.tail .head))))
      (start := .tail (.tail (.tail .head))) (values := .tail (.tail .head)))
  simp only [Core.Pure] at nextPure startPure valuesPure folded
  simp [foldCode, Core.Pure, Phrase.admitted, total_reads, stateTotal, elementTotal, rowsTotal,
    nextPure, startPure, valuesPure, folded]

theorem eval_foldCode (elementTotal : element.total = true) (stateTotal : state.total = true)
    {next : Val (element :: state :: context) (Accum ops state)}
    {start : Val context (Accum ops state)} {values : Val context (.list element)}
    (nextPure : Core.Pure next) (startPure : Core.Pure start) (valuesPure : Core.Pure values)
    (input : Env base context) (weight : NNReal) (rows : (ops.Rows state).denote base) :
    ops.read ((foldCode ops next start values).eval base
        (foldCode_pure ops elementTotal stateTotal nextPure startPure valuesPure) input weight
        rows) =
      scaled weight
        (ops.read (lastRows ops.read ops.empty
          (fun point value => next.eval base nextPure (value, point, input)) ops.tidied
          (Surface.Derived.ListLaw.denoteDecode base element (values.eval base valuesPure input))
          ((startCode ops start).eval base (startCode_pure ops stateTotal startPure) input)))
        (ops.read rows) := by
  have rowsTotal := ops.total stateTotal
  simp only [foldCode, phrase_eval, Ty.share]
  refine (congrArg ops.read
      (ops.eval_fold stateTotal rowsTotal (prependStep_pure ops stateTotal) (var_pure rowsTotal)
        (foldRowsCode_pure ops elementTotal stateTotal) _)).trans
    ?_
  refine (read_foldr_prepend ops stateTotal _ _ _).trans ?_
  simp only [foldRowsCode, phrase_eval, Var.get]
  rw [Surface.Derived.ListLaw.eval_foldValue base (advanceStep_pure ops elementTotal stateTotal)
      (startCode_pure ops stateTotal (var_pure
          (by simp [total_reads, ops.total stateTotal])))
      (reversedCode_pure elementTotal (var_pure
          (by simp [total_reads, elementTotal]))),
    eval_reversedCode elementTotal (var_pure
        (by simp [total_reads, elementTotal])), List.foldr_reverse]
  simp only [phrase_eval, Var.get]
  rw [eval_startCode ops stateTotal (var_pure
        (by simp [total_reads, rowsTotal])), eval_startCode ops stateTotal startPure input]
  simp only [phrase_eval, Var.get, eval_advanceStep ops elementTotal stateTotal]
  rfl

/-- Code whose rows are the fold's last rows, at the outer weight, in front of the
rows so far, adds the fold's measure. -/
theorem emits_of_lastRows {initial : Code context grade state}
    {step : Code (element :: state :: context) grade state} {values : Val context (.list element)}
    {start : Val context (Accum ops state)}
    {next : Val (element :: state :: context) (Accum ops state)}
    {code : Val context (Accum ops state)} (elementOrder : FirstOrder element)
    (stateTotal : state.total = true) (valuesPure : Core.Pure values)
    (initialEmits : Emits ops initial start) (stepEmits : Emits ops step next)
    (codePure : Core.Pure code)
    (reads : ∀ input weight rows,
      ops.read (code.eval base codePure input weight rows) =
        scaled weight
          (ops.read (lastRows ops.read ops.empty
            (fun point value => next.eval base stepEmits.pure (value, point, input)) ops.tidied
            (Surface.Derived.ListLaw.denoteDecode base element (values.eval base valuesPure input))
            ((startCode ops start).eval base (startCode_pure ops stateTotal initialEmits.pure)
              input)))
          (ops.read rows)) : Emits ops (Code.foldM initial step values) code := by
  refine ⟨codePure, fun environment result => ?_⟩
  obtain ⟨initialMeaning, initialLaw⟩ := initialEmits.sound environment result
  obtain ⟨stepMeaning, stepLaw⟩ := stepEmits.sound
    (FirstOrderContext.cons elementOrder (FirstOrderContext.cons result environment)) result
  have valuesSafe := Safe.of_pure valuesPure (region := Set.univ)
  refine ⟨⟨Fold.foldM_safe initialMeaning.safe stepMeaning.safe valuesSafe⟩,
    fun input weight rows => ?_⟩
  rw [FirstOrderInterpretation.kernel_foldM _ initialMeaning stepMeaning valuesPure valuesSafe
      input,
    reads input weight rows, measure_scaled]
  have last := measure_lastRows ops.read ops.empty result.space ops.read_empty
    (fun point value => next.eval base stepEmits.pure (value, point, input))
    (stepMeaning.stepKernelAt input)
    (fun value point weight rest =>
      (stepLaw (value, point, input) weight rest).trans
        (by simp only [FirstOrderInterpretation.stepKernelAt, Kernel.precomp_apply]))
    ops.tidied (ops.measure_tidied result.space)
    (Surface.Derived.ListLaw.denoteDecode base element (values.eval base valuesPure input))
    ((startCode ops start).eval base (startCode_pure ops stateTotal initialEmits.pure) input)
  rw [last, measure_start ops stateTotal initialEmits.pure input (initialLaw input)]

/-- A fold's emission runs the step over the list from the initial program's
rows, at any list the program computes. -/
@[trust_claim] theorem emits_foldM {initial : Code context grade state}
    {step : Code (element :: state :: context) grade state} {values : Val context (.list element)}
    {start : Val context (Accum ops state)}
    {next : Val (element :: state :: context) (Accum ops state)} (elementOrder : FirstOrder element)
    (stateTotal : state.total = true) (valuesPure : Core.Pure values)
    (initialEmits : Emits ops initial start) (stepEmits : Emits ops step next) :
    Emits ops (Code.foldM initial step values) (foldCode ops next start values) := by
  have elementTotal := elementOrder.total
  exact emits_of_lastRows ops elementOrder stateTotal valuesPure initialEmits stepEmits
    (foldCode_pure ops elementTotal stateTotal stepEmits.pure initialEmits.pure valuesPure)
    (eval_foldCode ops elementTotal stateTotal stepEmits.pure initialEmits.pure valuesPure)

/-! ### A list the program spells out

A cell's dimensions are fixed when it compiles, so its fold's list is spelled in
the source. The emission then applies one shared step per element, and the rows
are between applications: no list type is left at run time. The code grows by a
fixed amount per element. -/

/-- The pure elements of a list the program spells out. -/
inductive Spelled : Val context (.list element) → List {value : Val context element // Core.Pure value} → Prop
  | nil : Spelled .listNil []
  | cons {head : Val context element} {tail : Val context (.list element)}
      {rest : List {value : Val context element // Core.Pure value}} (pure : Core.Pure head) :
      Spelled tail rest → Spelled (.listCons head tail) (⟨head, pure⟩ :: rest)

/-- The elements of a list, when it is spelled out within `fuel` conses and each
is pure. Recursion on the fuel reduces in the kernel, so an acceptance check by
`rfl` reads through it. -/
def spelledWithin :
    (fuel : Nat) →
      (values : Val context (.list element)) →
      Option
        {elements : List {value : Val context element // Core.Pure value} // Spelled values elements}
  | _, .listNil => some ⟨[], .nil⟩
  | fuel + 1, .listCons head tail =>
      if pure : Core.Pure head then
        (spelledWithin fuel tail).map fun rest => ⟨⟨head, pure⟩ :: rest.1, .cons pure rest.2⟩
      else none
  | _, _ => none

/-- The elements of a list, when it is spelled out and each is pure. -/
def spelled? (values : Val context (.list element)) :
    Option
      {elements : List {value : Val context element // Core.Pure value} // Spelled values elements} :=
  spelledWithin values.size values

theorem Spelled.eval {values : Val context (.list element)}
    {elements : List {value : Val context element // Core.Pure value}}
    (spelled : Spelled values elements) (pure : Core.Pure values) (input : Env base context) :
    Surface.Derived.ListLaw.denoteDecode base element (values.eval base pure input) =
      elements.map fun value => value.1.eval base value.2 input := by
  induction spelled with
  | nil =>
      rw [Surface.Derived.ListLaw.eval_nilValue, Surface.Derived.ListLaw.denoteDecode_encode]
      rfl
  | cons headPure _ previous =>
      rw [Surface.Derived.ListLaw.eval_consValue, Surface.Derived.ListLaw.denoteDecode_encode,
        List.map_cons, previous ((Surface.Derived.List.consValue_pure_iff _ _).mp pure).2]

/-- The binders of a spelled fold's rows, newest first. -/
abbrev chainFrame (ops : ListOps.Carrier) (element state : Ty) (context : Ctx) : Ctx :=
  .arrow element (.arrow (ops.Rows state) (ops.Rows state)) ::
    ops.Rows state ::
    .arrow state (.arrow element (Accum ops state)) ::
    context

/-- One element, beneath the binders of a spelled fold's rows. -/
def chainElement {frame : Ty} {first : Ty} {step : Ty} (value : Val context element) :
    Val (frame :: first :: step :: context) element :=
  Phrase.weaken _ (Phrase.weaken _ (Phrase.weaken _ value))

theorem chainElement_pure {frame first step : Ty} {value : Val context element}
    (pure : Core.Pure value) :
    Core.Pure (chainElement (frame := frame) (first := first) (step := step) value) :=
  (Phrase.admitted_rename _ _).trans
    ((Phrase.admitted_rename _ _).trans ((Phrase.admitted_rename _ _).trans pure))

theorem eval_chainElement {frame first step : Ty} {value : Val context element}
    (pure : Core.Pure value) (framed : frame.denote base) (start : first.denote base)
    (function : step.denote base) (input : Env base context) :
    (chainElement (frame := frame) (first := first) (step := step) value).eval base
        (chainElement_pure pure) (framed, start, function, input) = value.eval base pure input := by
  exact (Universe.eval_weaken base _ _ _ _).trans
    ((Universe.eval_weaken base _ _ _ _).trans (Universe.eval_weaken base _ _ _ _))

/-- The rows after each element, from the rows `sofar`. -/
def chainRows (sofar : Val (chainFrame ops element state context) (ops.Rows state)) :
    List {value : Val context element // Core.Pure value} →
      Val (chainFrame ops element state context) (ops.Rows state)
  | [] => sofar
  | value :: others =>
      chainRows (ch% run, initial, advance ⊢ advance (chainElement value.1) sofar) others

theorem chainRows_pure (elementTotal : element.total = true) (stateTotal : state.total = true)
    {sofar : Val (chainFrame ops element state context) (ops.Rows state)}
    (sofarPure : Core.Pure sofar) :
    (elements : List {value : Val context element // Core.Pure value}) →
      Core.Pure (chainRows ops sofar elements)
  | [] => sofarPure
  | value :: others => by
      have rowsTotal := ops.total stateTotal
      refine chainRows_pure elementTotal stateTotal ?_ others
      have elementPure := chainElement_pure
        (frame := .arrow element (.arrow (ops.Rows state) (ops.Rows state)))
        (first := ops.Rows state) (step := .arrow state (.arrow element (Accum ops state))) value.2
      simp only [Core.Pure] at sofarPure elementPure
      simp [Core.Pure, Phrase.admitted, total_reads, elementTotal, rowsTotal, sofarPure,
        elementPure]

theorem eval_chainRows (elementTotal : element.total = true) (stateTotal : state.total = true)
    (advance : element.denote base → (ops.Rows state).denote base → (ops.Rows state).denote base)
    (start : (ops.Rows state).denote base)
    (function : (Ty.arrow state (.arrow element (Accum ops state))).denote base)
    (input : Env base context) {sofar : Val (chainFrame ops element state context) (ops.Rows state)}
    (sofarPure : Core.Pure sofar) :
    (elements : List {value : Val context element // Core.Pure value}) →
      (chainRows ops sofar elements).eval base
          (chainRows_pure ops elementTotal stateTotal sofarPure elements)
          (advance, start, function, input) =
        (elements.map fun value => value.1.eval base value.2 input).foldl
          (fun rows value => advance value rows)
          (sofar.eval base sofarPure (advance, start, function, input))
  | [] => rfl
  | value :: others => by
      have rowsTotal := ops.total stateTotal
      have elementPure := chainElement_pure
        (frame := .arrow element (.arrow (ops.Rows state) (ops.Rows state)))
        (first := ops.Rows state) (step := .arrow state (.arrow element (Accum ops state))) value.2
      have nextPure : Core.Pure (.app (.app (.var .head) (chainElement value.1)) sofar : Val
        (chainFrame ops element state context) (ops.Rows state)) := by
        have sofarAdmitted := sofarPure
        have elementAdmitted := elementPure
        simp only [Core.Pure] at sofarAdmitted elementAdmitted
        simp [Core.Pure, Phrase.admitted, total_reads, elementTotal, rowsTotal, sofarAdmitted,
          elementAdmitted]
      refine (eval_chainRows elementTotal stateTotal advance start function input nextPure
          others).trans
        ?_
      simp only [List.map_cons, List.foldl_cons, phrase_eval, Var.get]
      rw [eval_chainElement value.2]

/-- The rows of a spelled fold: the step and the first rows bound once, then the
step's advance applied per element. -/
def chainRowsCode (next : Val (element :: state :: context) (Accum ops state))
    (start : Val context (Accum ops state))
    (elements : List {value : Val context element // Core.Pure value}) :
    Val context (ops.Rows state) :=
  ch% (fun (run : state → element → Accum ops state) (initial : ops.Rows state) =>
    let advance := advanceStep ops run
    chainRows ops initial elements) (fun state element => next) (startCode ops start)

theorem chainRowsCode_pure (elementTotal : element.total = true) (stateTotal : state.total = true)
    {next : Val (element :: state :: context) (Accum ops state)}
    {start : Val context (Accum ops state)} (nextPure : Core.Pure next)
    (startPure : Core.Pure start)
    (elements : List {value : Val context element // Core.Pure value}) :
    Core.Pure (chainRowsCode ops next start elements) := by
  have rowsTotal := ops.total stateTotal
  have chained := chainRows_pure ops elementTotal stateTotal
    (var_pure
      (variable' := (.tail .head : Var (chainFrame ops element state context) (ops.Rows state)))
      rowsTotal)
    elements
  have advance := advanceStep_pure ops elementTotal stateTotal
    (run := (.tail .head : Var
      (ops.Rows state :: .arrow state (.arrow element (Accum ops state)) :: context) _))
  have first := startCode_pure ops stateTotal startPure
  simp only [Core.Pure] at nextPure chained advance first
  simp [chainRowsCode, Core.Pure, Phrase.admitted, total_reads, elementTotal, stateTotal, rowsTotal,
    nextPure, chained, advance, first]

theorem eval_chainRowsCode (elementTotal : element.total = true) (stateTotal : state.total = true)
    {next : Val (element :: state :: context) (Accum ops state)}
    {start : Val context (Accum ops state)} (nextPure : Core.Pure next)
    (startPure : Core.Pure start) (elements : List {value : Val context element // Core.Pure value})
    (input : Env base context) :
    (chainRowsCode ops next start elements).eval base
        (chainRowsCode_pure ops elementTotal stateTotal nextPure startPure elements) input =
      lastRows ops.read ops.empty
        (fun point value => next.eval base nextPure (value, point, input)) ops.tidied
        (elements.map fun value => value.1.eval base value.2 input)
        ((startCode ops start).eval base (startCode_pure ops stateTotal startPure) input) := by
  have rowsTotal := ops.total stateTotal
  simp only [chainRowsCode, phrase_eval, Ty.share]
  refine (eval_chainRows ops elementTotal stateTotal _ _ _ input
      (var_pure (variable' := .tail .head) rowsTotal) elements).trans
    ?_
  simp only [eval_advanceStep ops elementTotal stateTotal, phrase_eval, Var.get]
  rfl

/-- The emission of a spelled fold: its rows, at the outer weight, in front of the
rows so far. -/
def chainCode (next : Val (element :: state :: context) (Accum ops state))
    (start : Val context (Accum ops state))
    (elements : List {value : Val context element // Core.Pure value}) :
    Val context (Accum ops state) :=
  let prepend : Val context (.arrow (ops.Rows state) (Accum ops state)) :=
    ch% fun sourceRows weight rest => ops.fold (prependStep ops weight) rest sourceRows
  ch% prepend (chainRowsCode ops next start elements)

theorem chainCode_pure (elementTotal : element.total = true) (stateTotal : state.total = true)
    {next : Val (element :: state :: context) (Accum ops state)}
    {start : Val context (Accum ops state)} (nextPure : Core.Pure next)
    (startPure : Core.Pure start)
    (elements : List {value : Val context element // Core.Pure value}) :
    Core.Pure (chainCode ops next start elements) := by
  have rowsTotal := ops.total stateTotal
  have folded := ops.fold_pure
    (context := ops.Rows state :: (.real .nonneg) :: ops.Rows state :: context) stateTotal rowsTotal
    (prependStep_pure ops stateTotal (weight := .tail .head))
    (var_pure (variable' := .head) rowsTotal)
    (var_pure (variable' := .tail (.tail .head)) rowsTotal)
  have rowsPure := chainRowsCode_pure ops elementTotal stateTotal nextPure startPure elements
  simp only [Core.Pure] at folded rowsPure
  simp [chainCode, Core.Pure, Phrase.admitted, total_reads, rowsTotal, folded, rowsPure]

theorem eval_chainCode (elementTotal : element.total = true) (stateTotal : state.total = true)
    {next : Val (element :: state :: context) (Accum ops state)}
    {start : Val context (Accum ops state)} (nextPure : Core.Pure next)
    (startPure : Core.Pure start) (elements : List {value : Val context element // Core.Pure value})
    (input : Env base context) (weight : NNReal) (rows : (ops.Rows state).denote base) :
    ops.read ((chainCode ops next start elements).eval base
        (chainCode_pure ops elementTotal stateTotal nextPure startPure elements) input weight
        rows) =
      scaled weight
        (ops.read (lastRows ops.read ops.empty
          (fun point value => next.eval base nextPure (value, point, input)) ops.tidied
          (elements.map fun value => value.1.eval base value.2 input)
          ((startCode ops start).eval base (startCode_pure ops stateTotal startPure) input)))
        (ops.read rows) := by
  have rowsTotal := ops.total stateTotal
  simp only [chainCode, phrase_eval, Ty.share]
  refine (congrArg ops.read
      (ops.eval_fold stateTotal rowsTotal (prependStep_pure ops stateTotal) (var_pure rowsTotal)
        (var_pure rowsTotal) _)).trans
    ?_
  refine (read_foldr_prepend ops stateTotal _ _ _).trans ?_
  simp only [phrase_eval, Var.get]
  rw [eval_chainRowsCode ops elementTotal stateTotal nextPure startPure elements input]

/-- A spelled fold's emission adds the same measure as `foldCode`'s, with no list
at run time. -/
@[trust_claim] theorem emits_chain {initial : Code context grade state}
    {step : Code (element :: state :: context) grade state} {values : Val context (.list element)}
    {start : Val context (Accum ops state)}
    {next : Val (element :: state :: context) (Accum ops state)}
    {elements : List {value : Val context element // Core.Pure value}}
    (elementOrder : FirstOrder element) (stateTotal : state.total = true)
    (valuesPure : Core.Pure values) (spelled : Spelled values elements)
    (initialEmits : Emits ops initial start) (stepEmits : Emits ops step next) :
    Emits ops (Code.foldM initial step values) (chainCode ops next start elements) := by
  have elementTotal := elementOrder.total
  refine emits_of_lastRows ops elementOrder stateTotal valuesPure initialEmits stepEmits
    (chainCode_pure ops elementTotal stateTotal stepEmits.pure initialEmits.pure elements)
    (fun input weight rows => ?_)
  rw [spelled.eval valuesPure input]
  exact eval_chainCode ops elementTotal stateTotal stepEmits.pure initialEmits.pure elements input
    weight rows

end Folds

/-! ## The walk -/

/-- A thunk forced where it is written emits as its body. -/
theorem emits_force_thunk {body : Code context grade ty} {code : Val context (Accum ops ty)}
    (emits : Emits ops body code) : Emits ops (Phrase.force (Phrase.thunk body)) code := by
  refine ⟨emits.pure, fun environment result => ?_⟩
  obtain ⟨meaning, law⟩ := emits.sound environment result
  have forcedSafe : Meaning.Safe (Phrase.force (Phrase.thunk body)) Set.univ :=
    Meaning.Safe.force (Meaning.Safe.thunk meaning.safe)
  refine ⟨⟨forcedSafe⟩, fun input => ?_⟩
  have same : (FirstOrderInterpretation.mk (e := environment) (o := result) forcedSafe).kernel
      input = meaning.kernel input := by
    rw [FirstOrderInterpretation.kernel_apply, FirstOrderInterpretation.kernel_apply,
      Meaning.Safe.Equations.force_thunk body _ meaning.safe]
  rw [same]
  exact law input

/-- A function to a thunk, applied to a pure value and forced, emits as the
value bound before the thunk's body forced. -/
theorem emits_force_apply {argument : Ty}
    {suspended : Val (argument :: context) (.thunk .prob ty)} {value : Val context argument}
    {next : Val (argument :: context) (Accum ops ty)} {code : Val context (Accum ops ty)}
    (argumentOrder : FirstOrder argument) (valuePure : Core.Pure value)
    (bodyEmits : Emits ops (Phrase.force suspended) next)
    (bindEmits : Emits ops (Phrase.bind (Phrase.ret value) (Phrase.force suspended)) code) :
    Emits ops (Phrase.force (Phrase.app (Phrase.lam suspended) value)) code := by
  refine ⟨bindEmits.pure, fun environment result => ?_⟩
  obtain ⟨meaning, law⟩ := bindEmits.sound environment result
  obtain ⟨bodyMeaning, _⟩ := bodyEmits.sound (.cons argumentOrder environment) result
  have bodySafe := bodyMeaning.safe
  have suspendedSafe := bodySafe.force_child
  have valueSafe : Meaning.Safe value Set.univ := Meaning.Safe.of_pure valuePure _
  have functionSafe : Meaning.Safe (Phrase.lam suspended) Set.univ :=
    Meaning.Safe.lam suspendedSafe
  have appliedSafe : Meaning.Safe (Phrase.app (Phrase.lam suspended) value) Set.univ :=
    Meaning.Safe.app functionSafe valueSafe
  have forcedSafe : Meaning.Safe
      (Phrase.force (Phrase.app (Phrase.lam suspended) value)) Set.univ :=
    Meaning.Safe.force appliedSafe
  refine ⟨⟨forcedSafe⟩, fun input => ?_⟩
  have same : (FirstOrderInterpretation.mk (e := environment) (o := result) forcedSafe).kernel
      input = meaning.kernel input := by
    rw [FirstOrderInterpretation.kernel_apply, FirstOrderInterpretation.kernel_apply]
    refine congrArg (lawMeasure _ result) ?_
    refine (Meaning.Safe.Values.force_apply _ forcedSafe appliedSafe _).trans ?_
    refine (Meaning.Safe.Values.app_apply _ _ appliedSafe functionSafe valueSafe _).trans ?_
    refine (Meaning.Safe.Values.lam_apply suspended functionSafe suspendedSafe _ _).trans ?_
    refine Eq.trans ?_
      (Meaning.Safe.Equations.bind_ret_apply value (Phrase.force suspended) meaning.safe valueSafe
        bodySafe _).symm
    exact (Meaning.Safe.Values.force_apply suspended bodySafe suspendedSafe _).symm
  rw [same]
  exact law input

/-- What a thunk gives the walk: its body's emission. -/
def rowsThunk {body : Code context grade ty} (emitted : Result ops body) :
    Result ops (Phrase.force (Phrase.thunk body)) := do
  let ⟨_, emits⟩ ← emitted
  return ⟨_, emits_force_thunk ops emits⟩

/-- A function to a `Thunk Prob` applied to a value and forced: the value's
row before the forced body's emission. -/
def rowsApplied {argument : Ty} (suspended : Val (argument :: context) (.thunk .prob ty))
    (emitted : Result ops (Phrase.force suspended)) (value : Val context argument) :
    Result ops (Phrase.force (Phrase.app (Phrase.lam suspended) value)) := do
  let ⟨_, bodyEmits⟩ ← emitted
  match firstOrder? argument with
  | none => .error (.notFirstOrder "force" argument)
  | some order =>
      if tyTotal : ty.total = true then
        if valuePure : Core.Pure value then
          return ⟨_, emits_force_apply ops order.down valuePure bodyEmits
            (emits_bind ops order.down tyTotal (emits_ret ops order.down.total valuePure)
              bodyEmits)⟩
        else .error (.impure "force")
      else .error (.notTotal "force" ty)

/-- What a function gives the walk at an argument: at a `Thunk Prob` body,
`rowsApplied`; at any other body, a refusal. -/
def Suspended.bound {argument : Ty} :
    (result : Ty) → (body : Val (argument :: context) result) → Suspended ops result body →
      (value : Val context argument) → Suspended ops result (Phrase.app (Phrase.lam body) value)
  | .thunk .prob _, body, emitted, value => rowsApplied ops body emitted value
  | result, _, _, _ => Suspended.refuse ops result _

def rowsRet (value : Val context ty) : Result ops (.ret value) :=
  if tyTotal : ty.total = true then
    if pure : Core.Pure value then .ok ⟨_, emits_ret ops tyTotal pure⟩ else .error (.impure "ret")
  else .error (.notTotal "ret" ty)

def rowsScore (weight : Val context (.real .nonneg)) : Result ops (.score weight) :=
  if pure : Core.Pure weight then .ok ⟨_, emits_score ops pure⟩ else .error (.impure "score")

def rowsFail : Result ops (Code.fail : Code context .sfin ty) :=
  if tyTotal : ty.total = true then .ok ⟨_, emits_fail ops tyTotal⟩
  else .error (.notTotal "fail" ty)

def rowsLift {source : Code context .prob ty} (emitted : Result ops source) :
    Result ops source.lift := do
  let ⟨_, emits⟩ ← emitted
  return ⟨_, emits_lift ops emits⟩

def rowsCategorical (source : Code context grade ty)
    (call : Distributions.Categorical.Code.Call source) : Result ops source := by
  obtain ⟨count, nonzero, weights, sameJudgment, same⟩ := call
  cases sameJudgment
  obtain rfl := eq_of_heq same
  haveI := nonzero
  exact if pure : Core.Pure weights then .ok ⟨_, emits_categorical ops pure⟩
  else .error (.impure "categorical")

def rowsScoreBind {right : Grade} (score : Val context (.real .nonneg))
    {body : Code (.unit :: context) right ty} (following : Result ops body) :
    Result ops (.bind (.score score) body) := do
  let ⟨_, bodyEmits⟩ ← following
  if tyTotal : ty.total = true then
    if pure : Core.Pure score then return ⟨_, emits_scoreBind ops tyTotal pure bodyEmits⟩
    else .error (.impure "score")
  else .error (.notTotal "bind" ty)

/-- A bind: a score before a continuation by the score-bind rule, which builds
no row, a categorical call by its rule, and otherwise the two parts' rows in
sequence. -/
def rowsBind {first : Ty} {left right : Grade} {source : Code context left first}
    {body : Code (first :: context) right ty} (emitted : Result ops source)
    (following : Result ops body) : Result ops (.bind source body) :=
  match source, body, emitted, following with
  | .score weight, _, _, following => rowsScoreBind ops weight following
  | source, body, emitted, following =>
      match Distributions.Categorical.Code.call? (.bind source body) with
      | some call => rowsCategorical ops _ call
      | none =>
          do
            let ⟨_, sourceEmits⟩ ← emitted
            let ⟨_, bodyEmits⟩ ← following
            match firstOrder? first with
            | none => .error (.notFirstOrder "bind" first)
            | some evidence =>
                if tyTotal : ty.total = true then
                  return ⟨_, emits_bind ops evidence.down tyTotal sourceEmits bodyEmits⟩
                else .error (.notTotal "bind" ty)

def rowsCases {left right : Ty} (scrutinee : Val context (.sum left right))
    {first : Code (left :: context) grade ty} {second : Code (right :: context) grade ty}
    (firstEmitted : Result ops first) (secondEmitted : Result ops second) :
    Result ops (.sumCases scrutinee first second) := do
  let ⟨_, firstEmits⟩ ← firstEmitted
  let ⟨_, secondEmits⟩ ← secondEmitted
  match firstOrder? left, firstOrder? right with
  | none, _ => .error (.notFirstOrder "sumCases" left)
  | _, none => .error (.notFirstOrder "sumCases" right)
  | some leftOrder, some rightOrder =>
      if tyTotal : ty.total = true then
        if pure : Core.Pure scrutinee then
          return ⟨_, emits_sumCases ops leftOrder.down rightOrder.down tyTotal pure firstEmits secondEmits⟩
        else .error (.impure "sumCases")
      else .error (.notTotal "sumCases" ty)

def rowsPrim :
    (primitive : Prim) →
      (arguments : Phrase context (.args primitive.parameters)) →
      Result ops (.prim primitive arguments)
  | .require _, .argsCons _ .argsNil => .error (.outside "require")
  | _, _ => .error (.outside "prim")

def rowsSuperpose {index : Ty} (countable : Key index) {body : Code (index :: context) .sfin ty}
    (bodyEmitted : Result ops body) : Result ops (.superpose countable body) := do
  let ⟨_, bodyEmits⟩ ← bodyEmitted
  match Superpose.infer countable with
  | none => .error (.outside "superpose")
  | some finite =>
      if tyTotal : ty.total = true then
        return ⟨_, emits_superpose ops countable (Superpose.FiniteKey.finite finite) tyTotal bodyEmits⟩
      else .error (.notTotal "superpose" ty)

/-- A fold's emission from its initial program's and its step's. -/
def rowsFold {element state : Ty} {initial : Code context grade state}
    {step : Code (element :: state :: context) grade state} (values : Val context (.list element))
    (initialEmitted : Result ops initial) (stepEmitted : Result ops step) :
    Result ops (Code.foldM initial step values) := do
  let ⟨_, initialEmits⟩ ← initialEmitted
  let ⟨_, stepEmits⟩ ← stepEmitted
  match firstOrder? element with
  | none => .error (.notFirstOrder "foldM" element)
  | some evidence =>
      if stateTotal : state.total = true then
        if pure : Core.Pure values then
          match spelled? values with
          | some ⟨_, spelled⟩ =>
              return ⟨_, emits_chain ops evidence.down stateTotal pure spelled initialEmits stepEmits⟩
          | none => return ⟨_, emits_foldM ops evidence.down stateTotal pure initialEmits stepEmits⟩
        else .error (.impure "foldM")
      else .error (.notTotal "foldM" state)

/-- The rows walk: a rule per program node it handles, a refusal by name for any
other, and nothing from values. -/
def algebra : Phrase.Algebra (Motive ops) where
  var _ := Suspended.refuse ops _ _
  unit := PUnit.unit
  atomEq _ _ _ _ := PUnit.unit
  indexEq _ _ _ _ := PUnit.unit
  indexArith _ _ _ _ _ := Suspended.refuse ops _ _
  literal _ _ := Suspended.refuse ops _ _
  pair _ _ _ _ := PUnit.unit
  projectFirst _ _ := Suspended.refuse ops _ _
  projectSecond _ _ := Suspended.refuse ops _ _
  inl _ _ := PUnit.unit
  inr _ _ := PUnit.unit
  valueSumCases _ _ _ _ _ _ := Suspended.refuse ops _ _
  lam body suspended := Suspended.bound ops _ body suspended
  app _ argument suspended _ := suspended argument
  ite _ _ _ _ _ _ := Suspended.refuse ops _ _
  nullary _ := Suspended.refuse ops _ _
  unary _ _ _ := Suspended.refuse ops _ _
  binary _ _ _ _ _ := Suspended.refuse ops _ _
  reduce _ _ _ _ := Suspended.refuse ops _ _
  tabulate _ _ := PUnit.unit
  tensorIndex _ _ _ _ := Suspended.refuse ops _ _
  dotGeneral _ _ _ _ _ _ _ := Suspended.refuse ops _ _
  scatterAdd _ _ _ _ _ _ _ := Suspended.refuse ops _ _
  roll _ _ := PUnit.unit
  unroll _ _ _ := Suspended.refuse ops _ _
  fold _ _ _ _ _ := Suspended.refuse ops _ _
  argsNil := PUnit.unit
  argsCons _ _ _ _ := PUnit.unit
  thunk _ emitted := rowsThunk ops emitted
  ret value _ := rowsRet ops value
  prim primitive arguments _ := rowsPrim ops primitive arguments
  lift _ emitted := rowsLift ops emitted
  bind _ _ emitted following := rowsBind ops emitted following
  score weight _ := rowsScore ops weight
  sumCases scrutinee _ _ _ firstEmitted secondEmitted := rowsCases ops scrutinee firstEmitted
    secondEmitted
  superpose countable _ emitted := rowsSuperpose ops countable emitted
  mem _ _ _ := .error (.outside "mem")
  memRec _ _ _ _ _ _ := .error (.outside "mem rec: layered table")
  vmap _ _ _ _ := .error (.outside "vmap")
  force _ suspended := suspended
  promote _ _ := .error (.outside "promote")
  fail := rowsFail ops
  fix _ _ _ _ := .error (.outside "fix")
  rankFix _ _ _ _ _ _ _ := .error (.outside "rankFix")
  foldM _ _ rows initialEmitted stepEmitted _ := rowsFold ops rows initialEmitted stepEmitted
  normalizeTotal _ _ := .error (.outside "normalizeTotal")

/-- A program's emission and its proof, or the reason there is none. -/
def emit (source : Code context grade ty) : Result ops source := Phrase.walk (algebra ops) source

/-! ## Programs by their spelling

`Emitted` reads a program by its spelling first: a `foldM`, a score before a
continuation, and the binds, lifts and cases around them have their rules here,
and anything else is the walk's. A module that extends the walk's bind gives
`Emitted` a bind with the same rule at a higher priority, so a bind reads alike
whether its program is named or spelled in constructors. -/

/-- Typeclass driving syntax-directed finite enumeration of a λCh program
`source` under row-carrier operations `ops`: stores either a certified
`Emits ops source code` pair or a structured refusal explaining why `source`
cannot be enumerated.

Higher-priority instances match structured constructs (such as categorical
draws, binds, score-binds, lifts, sum cases, finite superpositions, and list
folds) before falling back to the generic `emit` walk.

Synthesized automatically by `Walk.tableOf` (via `infer_emitted`) during
`derive`. Library authors add `Emitted` instances to teach exact enumeration
about new discrete idioms. -/
@[api rules]
class Emitted (source : Code context grade ty) where
  /-- The emission with its proof, or the reason there is none. -/
  result : Result ops source

@[instance_reducible] def Emitted.ret {value : Val context ty} (total : ty.total = true)
    (pure : Core.Pure value) : Emitted ops (.ret value) :=
  ⟨.ok ⟨_, emits_ret ops total pure⟩⟩

instance (priority := low) (source : Code context grade ty) : Emitted ops source := ⟨emit ops source⟩

instance {count : Nat} [NeZero count] (weights : Val context (.tensor [count] (.real .nonneg))) :
    Emitted ops (Distributions.Categorical.Code.code count weights) where
  result :=
    if pure : Core.Pure weights then .ok ⟨_, emits_categorical ops pure⟩
    else .error (.impure "categorical")

instance {sourceContext : Ctx} {source : Code sourceContext grade ty}
    (rename : Renaming sourceContext context) [emitted : Emitted ops source] :
    Emitted ops (source.rename rename) where
  result := do
    let ⟨code, emits⟩ ← emitted.result
    return ⟨code.rename rename, emits.rename ops rename⟩

def rowsSubst {sourceContext : Ctx} {source : Code sourceContext grade ty}
    (substitution : Substitution sourceContext context) (emitted : Result ops source)
    (fallback : Result ops (source.subst substitution)) :
    Result ops (source.subst substitution) :=
  match FirstOrderContext.decide? sourceContext, emitted with
  | some order, .ok table =>
      match substPure? sourceContext substitution with
      | isTrue pure => .ok ⟨_, table.2.subst ops order.down substitution pure⟩
      | isFalse _ => fallback
  | _, _ => fallback

instance (priority := default - 1) {sourceContext : Ctx} {source : Code sourceContext grade ty}
    (substitution : Substitution sourceContext context) [emitted : Emitted ops source] :
    Emitted ops (source.subst substitution) :=
  ⟨rowsSubst ops substitution emitted.result (emit ops (source.subst substitution))⟩

instance {element state : Ty} {initial : Code context grade state}
    {step : Code (element :: state :: context) grade state} {values : Val context (.list element)}
    [first : Emitted ops initial] [each : Emitted ops step] :
    Emitted ops (Code.foldM initial step values) :=
  ⟨rowsFold ops values first.result each.result⟩

instance {first : Ty} {left right : Grade} {source : Code context left first}
    {body : Code (first :: context) right ty} [emitted : Emitted ops source]
    [following : Emitted ops body] : Emitted ops (.bind source body) :=
  ⟨rowsBind ops emitted.result following.result⟩

instance (priority := high) {right : Grade} {score : Val context (.real .nonneg)}
    {body : Code (.unit :: context) right ty} [following : Emitted ops body] :
    Emitted ops (.bind (.score score) body) :=
  ⟨rowsScoreBind ops score following.result⟩

instance {source : Code context .prob ty} [emitted : Emitted ops source] :
    Emitted ops source.lift :=
  ⟨rowsLift ops emitted.result⟩

instance {left right : Ty} {scrutinee : Val context (.sum left right)}
    {first : Code (left :: context) grade ty} {second : Code (right :: context) grade ty}
    [firstEmitted : Emitted ops first] [secondEmitted : Emitted ops second] :
    Emitted ops (.sumCases scrutinee first second) :=
  ⟨rowsCases ops scrutinee firstEmitted.result secondEmitted.result⟩

section

open Ch.Surface.Derived.Declared.Term (CodeArms casesCode parts)

instance lastArmRows {head : Ty} {value : Val context head}
    {arm : Code (head :: context) grade ty} [body : Emitted ops arm] :
    Emitted ops ((CodeArms.last arm).select value) := by
  cases grade <;> simp only [CodeArms.select] <;> infer_instance

instance remainingArmRows {first next : Ty} {rest : List Ty}
    {value : Val context (Ty.sumOf (first :: next :: rest))}
    {arm : Code (first :: context) grade ty}
    {others : CodeArms grade ty (Ty.sumOf (next :: rest) :: context) (next :: rest)}
    [body : Emitted ops arm] [later : Emitted ops (others.select (.var .head))] :
    Emitted ops ((CodeArms.cons arm others).select value) :=
  ⟨rowsCases ops value body.result later.result⟩

instance declaredRows {children : Children} {fields : Fields children} {sort : Nat}
    {tree : Val context (.data children fields sort)}
    {arms : CodeArms grade ty context (parts fields (.data children fields) sort)}
    [branches : Emitted ops (arms.select (.unroll tree ⟨rfl⟩))] :
    Emitted ops (casesCode tree arms) := branches

end

/-- Finite runtime enumeration of a bounded retry at a literal fuel `count`. -/
def retryWithinCode {ty : Ty} :
    Nat → Val context (Accum ops (.sum .unit ty)) → Val context (Accum ops (.sum .unit ty))
  | 0, _ => retCode ops (.inl .unit)
  | count + 1, attempt =>
      bindCode ops
        (sumCasesCode ops (.var .head)
          (((retryWithinCode count attempt).rename (Renaming.weaken (.sum .unit ty))).rename
            (Renaming.weaken .unit))
          (retCode ops (.inr (.var .head))))
        attempt

@[trust_claim] theorem emits_retryWithinAt {ty : Ty}
    {attempt : Code context .prob (.sum .unit ty)}
    {code : Val context (Accum ops (.sum .unit ty))}
    (tyOrder : FirstOrder ty) (tyTotal : ty.total = true)
    (attemptEmits : Emits ops attempt code) :
    (count : Nat) →
      Emits ops (Surface.Derived.RetryWithin.retryWithin (.nat count) attempt)
        (retryWithinCode ops count code)
  | 0 => by
      have sumTotal : (Ty.sum .unit ty).total = true := by simp [Ty.total, tyTotal]
      have inlPure : Core.Pure (.inl .unit : Val context (.sum .unit ty)) := by
        simp [Core.Pure, Phrase.admitted, Ty.total, tyTotal]
      have baseEmits := emits_ret ops (value := (.inl .unit : Val context (.sum .unit ty)))
        sumTotal inlPure
      refine ⟨baseEmits.pure, fun environment result => ?_⟩
      obtain ⟨attemptMeaning, _⟩ := attemptEmits.sound environment result
      obtain ⟨retMeaning, retLaw⟩ := baseEmits.sound environment result
      refine ⟨FirstOrderInterpretation.retryWithinAt (o := result.sum_right) 0 attemptMeaning,
        fun input => ?_⟩
      rw [FirstOrderInterpretation.kernel_retryWithinAt_zero (o := result.sum_right)
          attemptMeaning input]
      have retEq : retMeaning.kernel input =
          Measure.dirac (Space.sum (Space.discrete Unit) result.sum_right.space) (Sum.inl ()) := by
        rw [FirstOrderInterpretation.kernel_ret_eval inlPure retMeaning input]
        simp only [phrase_eval]
        rfl
      rw [← retEq]
      exact retLaw input
  | count + 1 => by
      have sumTotal : (Ty.sum .unit ty).total = true := by simp [Ty.total, tyTotal]
      have prevEmits := emits_retryWithinAt tyOrder tyTotal attemptEmits count
      have inrPure : Core.Pure (.inr (.var .head) : Val (ty :: .sum .unit ty :: context)
          (.sum .unit ty)) := by
        simp [Core.Pure, Phrase.admitted, Ty.total, tyTotal]
      have headPure : Core.Pure (.var .head : Val (.sum .unit ty :: context) (.sum .unit ty)) :=
        var_pure sumTotal
      have prevRenamed :
          Emits ops
            (((Surface.Derived.RetryWithin.retryWithin (.nat count) attempt).rename
                (Renaming.weaken (.sum .unit ty))).rename (Renaming.weaken .unit))
            (((retryWithinCode ops count code).rename
                (Renaming.weaken (.sum .unit ty))).rename (Renaming.weaken .unit)) :=
        (prevEmits.rename ops (Renaming.weaken (.sum .unit ty))).rename ops (Renaming.weaken .unit)
      have stepEmits :
          Emits ops
            (.bind attempt
              (.sumCases (.var .head)
                (((Surface.Derived.RetryWithin.retryWithin (.nat count) attempt).rename
                    (Renaming.weaken (.sum .unit ty))).rename (Renaming.weaken .unit))
                (.lift (.ret (.inr (.var .head))))))
            (retryWithinCode ops (count + 1) code) :=
        emits_bind ops (.sum .unit tyOrder) sumTotal attemptEmits
          (emits_sumCases ops .unit tyOrder sumTotal headPure
            prevRenamed
            (emits_lift ops (emits_ret ops sumTotal inrPure)))
      refine ⟨stepEmits.pure, fun environment result => ?_⟩
      obtain ⟨attemptMeaning, _⟩ := attemptEmits.sound environment result
      obtain ⟨stepMeaning, stepLaw⟩ := stepEmits.sound environment result
      refine ⟨FirstOrderInterpretation.retryWithinAt (o := result.sum_right) (count + 1)
          attemptMeaning, fun input => ?_⟩
      have prevMeaning := FirstOrderInterpretation.retryWithinAt (o := result.sum_right) count
        attemptMeaning
      have prevWeak1 := prevMeaning.rename (Renaming.weaken (.sum .unit ty))
        (FirstOrderContext.cons (.sum .unit tyOrder) environment)
      have prevWeak2 := prevWeak1.rename (Renaming.weaken .unit)
        (FirstOrderContext.cons .unit (FirstOrderContext.cons (.sum .unit tyOrder) environment))
      have kernelEq :
          (FirstOrderInterpretation.retryWithinAt (o := result.sum_right) (count + 1)
              attemptMeaning).kernel input =
            stepMeaning.kernel input := by
        rw [FirstOrderInterpretation.kernel_retryWithinAt_succ (o := result.sum_right) count
            attemptMeaning input]
        have bodyMeaning : FirstOrderInterpretation
            (FirstOrderContext.cons (.sum .unit tyOrder) environment) result
            (.sumCases (.var .head)
              (((Surface.Derived.RetryWithin.retryWithin (.nat count) attempt).rename
                  (Renaming.weaken (.sum .unit ty))).rename (Renaming.weaken .unit))
              (.lift (.ret (.inr (.var .head))))) :=
          .sumCases .unit tyOrder headPure prevWeak2 ((FirstOrderInterpretation.ret inrPure).lift)
        have stepEq : stepMeaning = attemptMeaning.bind bodyMeaning := rfl
        rw [stepEq, FirstOrderInterpretation.kernel_bind attemptMeaning bodyMeaning input]
        refine congrArg (Measure.bind (attemptMeaning.kernel input)) (Kernel.ext fun outcome => ?_)
        rw [Kernel.precomp_apply,
          FirstOrderInterpretation.kernel_sumCases_apply .unit tyOrder bodyMeaning
            prevWeak2 ((FirstOrderInterpretation.ret inrPure).lift) headPure (outcome, input)]
        simp only [phrase_eval, Var.get]
        cases outcome with
        | inl _ =>
            rw [Kernel.copair_inl, Kernel.const_apply]
            change prevMeaning.kernel input = prevWeak2.kernel ((), Sum.inl (), input)
            rw [FirstOrderInterpretation.kernel_rename_apply prevWeak2 prevWeak1,
              FirstOrderInterpretation.kernel_rename_apply prevWeak1 prevMeaning,
              Renaming.eval_weaken, Renaming.eval_weaken]
        | inr value =>
            rw [Kernel.copair_inr, Kernel.deterministic_apply]
            change _ = (FirstOrderInterpretation.ret inrPure).lift.kernel
                (value, Sum.inr value, input)
            rw [FirstOrderInterpretation.kernel_lift_apply,
              FirstOrderInterpretation.kernel_ret_eval inrPure]
            simp only [phrase_eval, Var.get]
      rw [kernelEq]
      exact stepLaw input

@[trust_claim] theorem emits_promote_retryWithinAt {ty : Ty}
    {attempt : Code context .prob (.sum .unit ty)}
    {code : Val context (Accum ops (.sum .unit ty))}
    (count : Nat) (attemptEmits : Emits ops attempt code)
    {retryCode : Val context (Accum ops (.sum .unit ty))}
    (retryEmits : Emits ops (Surface.Derived.RetryWithin.retryWithin (.nat count) attempt)
      retryCode) :
    Emits ops (Code.promote (Surface.Derived.RetryWithin.retryWithin (.nat count) attempt))
      retryCode := by
  refine ⟨retryEmits.pure, fun environment result => ?_⟩
  obtain ⟨attemptMeaning, _⟩ := attemptEmits.sound environment result
  obtain ⟨retryMeaning, retryLaw⟩ := retryEmits.sound environment result
  have promotedMeaning : FirstOrderInterpretation environment result
      (Code.promote (Surface.Derived.RetryWithin.retryWithin (.nat count) attempt)) :=
    ⟨Safe.promote_retryWithin (.nat count) attempt (Safe.nat count) attemptMeaning.safe⟩
  refine ⟨promotedMeaning, fun input => ?_⟩
  rw [FirstOrderInterpretation.kernel_promote_apply promotedMeaning retryMeaning input]
  exact retryLaw input

def rowsRetryWithin {ty : Ty} (count : Nat) {attempt : Code context .prob (.sum .unit ty)}
    (attemptEmitted : Result ops attempt) :
    Result ops (Surface.Derived.RetryWithin.retryWithin (.nat count) attempt) := do
  let ⟨_, attemptEmits⟩ ← attemptEmitted
  match firstOrder? ty with
  | none => .error (.notFirstOrder "retryWithin" ty)
  | some evidence =>
      if tyTotal : ty.total = true then
        return ⟨_, emits_retryWithinAt ops evidence.down tyTotal attemptEmits count⟩
      else .error (.notTotal "retryWithin" ty)

def rowsPromoteRetryWithin {ty : Ty} (count : Nat) {attempt : Code context .prob (.sum .unit ty)}
    (attemptEmitted : Result ops attempt) :
    Result ops (Code.promote (Surface.Derived.RetryWithin.retryWithin (.nat count) attempt)) := do
  let ⟨_, attemptEmits⟩ ← attemptEmitted
  let ⟨_, retryEmits⟩ ← rowsRetryWithin ops count attemptEmitted
  return ⟨_, emits_promote_retryWithinAt ops count attemptEmits retryEmits⟩

instance {index : Ty} (countable : Key index) {body : Code (index :: context) .sfin ty}
    [bodyEmitted : Emitted ops body] : Emitted ops (.superpose countable body) :=
  ⟨rowsSuperpose ops countable bodyEmitted.result⟩

instance collectRows {item : Ty} {items : Val context (.list item)}
    {step : Code (item :: .list ty :: context) grade ty}
    [each : Emitted ops step] : Emitted ops (Surface.Derived.List.collectM items step) := by
  cases grade <;> unfold Surface.Derived.List.collectM <;> infer_instance

instance {ty : Ty} {count : Nat} {attempt : Code context .prob (.sum .unit ty)}
    [attemptEmitted : Emitted ops attempt] :
    Emitted ops (Surface.Derived.RetryWithin.retryWithin (.nat count) attempt) :=
  ⟨rowsRetryWithin ops count attemptEmitted.result⟩

instance {ty : Ty} {count : Nat} {attempt : Code context .prob (.sum .unit ty)}
    [attemptEmitted : Emitted ops attempt] :
    Emitted ops (Code.promote (Surface.Derived.RetryWithin.retryWithin (.nat count) attempt)) :=
  ⟨rowsPromoteRetryWithin ops count attemptEmitted.result⟩

/-- An emission rule gated by a decidable `Bool` side-condition. `synthesizeEmission`
verifies `check = true` once by kernel reduction (`Kernel.kernelEquation`) and passes
the resulting proof constant to `build`, so the emitted table never computes `check`
during `whnf`, `tableOf`, or `#deliver` exposure. -/
class CheckedEmitted (source : Code context grade ty) where
  check : Bool
  refusal : Refusal
  build : check = true → Result ops source

@[instance_reducible] def Emitted.ofChecked {source : Code context grade ty}
    (checked : CheckedEmitted ops source) (holds : checked.check = true) :
    Emitted ops source :=
  ⟨checked.build holds⟩

@[instance_reducible] def Emitted.refused {source : Code context grade ty}
    (refusal : Refusal) : Emitted ops source :=
  ⟨.error refusal⟩

@[instance_reducible] def Emitted.restated {source target : Code context grade ty}
    (equation : source = target) (emitted : Emitted ops target) : Emitted ops source where
  result :=
    match emitted.result with
    | .error error => .error error
    | .ok ⟨code, law⟩ => .ok ⟨code, by cases equation; exact law⟩

open Lean Meta Elab Tactic in
meta def emissionRuleHead? (rule : Expr) : MetaM (Option Name) := do
  forallTelescopeReducing (← inferType rule) fun _ conclusion => do
    if conclusion.isAppOf ``Emitted || conclusion.isAppOf ``CheckedEmitted then
      return conclusion.getAppArgs.back!.getAppFn.constName?
    return none

open Lean Meta Elab Tactic in
meta def collectHeads (query : Expr) : MetaM (Std.HashSet Name) := do
  let entries ← (← getGlobalInstancesIndex).getUnify query
  let mut heads := {}
  for entry in entries do
    if let some head ← emissionRuleHead? entry.val then heads := heads.insert head
    let beneath ← forallTelescopeReducing (← inferType entry.val) fun _ conclusion => do
      if conclusion.isAppOf ``Emitted || conclusion.isAppOf ``CheckedEmitted then
        return (← whnfR conclusion.getAppArgs.back!).getAppFn.constName?
      return none
    if let some head := beneath then heads := heads.insert head
  return heads

open Lean Meta Elab Tactic in
meta def emissionHeads (goal : Expr) : MetaM (Std.HashSet Name × Std.HashSet Name) := do
  let arguments := goal.getAppArgs
  let source ← mkFreshExprMVar (← inferType arguments.back!)
  let query := mkAppN goal.getAppFn (arguments.set! (arguments.size - 1) source)
  let checkedQuery := mkAppN (mkConst ``CheckedEmitted) (arguments.set! (arguments.size - 1) source)
  let regular ← collectHeads query
  let checked ← collectHeads checkedQuery
  let mut all := regular
  for head in checked do
    all := all.insert head
  return (all, checked)

open Lean Meta Elab Tactic in
meta partial def synthesizeEmission (goal : Expr) (known : Option Expr := none) :
    StateT Nat MetaM Expr := do
  let remaining ← get
  if remaining == 0 then throwError "runtime receipt synthesis exhausted its source budget"
  modify (· - 1)
  let remaining ← get
  let goal ← instantiateMVars goal
  unless goal.isAppOf ``Emitted do throwError "runtime receipt synthesis expected Emitted"
  let arguments := goal.getAppArgs
  let source := arguments.back!
  let (heads, checkedHeads) ← emissionHeads goal
  let view ← Surface.Program.View.ProgramView.read remaining source
    (fun program => pure (program.getAppFn.constName?.any heads.contains))
    (sourceDefinitions := true)
  modify (· - min remaining view.attempts)
  if view.exhausted then throwError "runtime receipt synthesis exhausted its source budget"
  unless view.program.getAppFn.constName?.any heads.contains do
    return ← match known with
      | some instance_ => pure instance_
      | none => synthInstance goal
  if view.program.getAppFn.constName?.any checkedHeads.contains then
    let checkedGoal :=
      mkAppN (mkConst ``CheckedEmitted) (arguments.set! (arguments.size - 1) view.program)
    if let .some checkedInst ← trySynthInstance checkedGoal then
      if (← emissionRuleHead? checkedInst.getAppFn).isSome then
        let mut checkedArgs := checkedInst.getAppArgs
        for index in [:checkedArgs.size] do
          let argument := checkedArgs[index]!
          let type ← instantiateMVars (← inferType argument)
          if type.isAppOf ``Emitted then
            checkedArgs := checkedArgs.set! index (← synthesizeEmission type (some argument))
        let checkedInst := mkAppN checkedInst.getAppFn checkedArgs
        let checkExpr ←
          mkAppOptM ``CheckedEmitted.check #[none, none, none, none, none, some checkedInst]
        let eq ← mkEq checkExpr (mkConst ``Bool.true)
        let holds? ←
          try
            let holds ← RePPL.Meta.Kernel.kernelEquation eq
            pure (some holds)
          catch error =>
            if error.isInterrupt then throw error
            pure none
        let emittedInst ← match holds? with
          | some holds => mkAppM ``Emitted.ofChecked #[arguments[0]!, checkedInst, holds]
          | none =>
              let refusal ←
                mkAppOptM ``CheckedEmitted.refusal #[none, none, none, none, none, some checkedInst]
              mkAppOptM ``Emitted.refused
                #[some arguments[0]!, some arguments[1]!, some arguments[2]!, some arguments[3]!,
                  some view.program, some refusal]
        if view.expansions.isEmpty then return emittedInst
        return ← mkAppM ``Emitted.restated #[arguments[0]!, view.equation, emittedInst]
  let viewed ← if view.expansions.isEmpty then pure goal
    else mkAppM ``Emitted #[arguments[0]!, view.program]
  let instance_ ← match known with
    | some instance_ => if view.expansions.isEmpty then pure instance_ else synthInstance viewed
    | none => synthInstance viewed
  if (← emissionRuleHead? instance_.getAppFn).isNone then
    return ← match known with
      | some instance_ => pure instance_
      | none => synthInstance goal
  let mut instanceArguments := instance_.getAppArgs
  for index in [:instanceArguments.size] do
    let argument := instanceArguments[index]!
    let type ← instantiateMVars (← inferType argument)
    if type.isAppOf ``Emitted then
      instanceArguments := instanceArguments.set! index (← synthesizeEmission type (some argument))
  let instance_ := mkAppN instance_.getAppFn instanceArguments
  if view.expansions.isEmpty then return instance_
  mkAppM ``Emitted.restated #[arguments[0]!, view.equation, instance_]

open Lean Meta Elab Tactic in
elab "infer_emitted" : tactic => do
  let goal ← getMainGoal
  let value ← (synthesizeEmission (← goal.getType)).run' 128
  goal.assign value
  replaceMainGoal []

/-- An emission over the carrier that keeps every path is an emission over the
list carrier: the two read a table the same way, and an emission's law does not
mention `tidy`. -/
theorem Emits.ofPaths {source : Code context grade ty}
    {code : Val context (Accum ListOps.pathCarrier ty)}
    (emits : Emits ListOps.pathCarrier source code) :
    Emits ListOps.listCarrier source code :=
  ⟨emits.pure, emits.sound⟩

/-- A table over the carrier that keeps every path, as a table over the list
carrier. -/
def ofPaths {source : Code context grade ty}
    (table : {code : Val context (Accum ListOps.pathCarrier ty) //
      Emits ListOps.pathCarrier source code}) :
    {code : Val context (Accum ListOps.listCarrier ty) //
      Emits ListOps.listCarrier source code} :=
  ⟨table.1, Emits.ofPaths table.2⟩

/-- Constructs a certified finite-enumeration accumulator `{code // Emits ops source code}`
by synthesizing an `Emitted ops source` instance (`infer_emitted`, up to 128
source-view steps) and checking `emitted.result.isOk = true` by kernel
reduction (`kernel_rfl`).

Supports pure returns, pure scores, failure, lifts, binds, sum cases,
finite-key superpositions (`Unit`, `Bool`, `Fin`, and products/sums thereof),
list folds, static/runtime categorical draws, uniform-threshold partitions,
inline thunks, and `normalizeOk` (requiring total result types and first-order
intermediate types). Refuses arbitrary continuous draws, opaque forces,
memoization, `vmap`, and general recursion unless covered by a registered
`Emitted` instance.

Invoked automatically as the default `emission` argument of exact rules
(`enumeratedMassAt`, `enumeratedBlockAt`, `enumeratedSamplerAt`,
`exactBlockWeighted`) inside `derive`. Callers may also pass a custom `Emits`
proof directly. -/
@[api rules]
def tableOf (source : Code context grade ty) (emitted : Emitted ops source := by infer_emitted)
    (accepted : emitted.result.isOk = true := by kernel_rfl) :
    {code : Val context (Accum ops ty) // Emits ops source code} :=
  match emitted.result, accepted with
  | .ok table, _ => table
  | .error _, refused => absurd refused Bool.false_ne_true

/-! ## A carrier's integrals -/

section Integrals

open Probability.Algebra
open Universe (eval_weaken)

variable (ops : ListOps.Carrier) {context : Ctx} {ty : Ty}

/-- The integral of `test` against the rows bound at the head: the test bound
once as a function, then weight times test folded over the rows. -/
def carrierExpect (test : Val (ty :: context) (.real .nonneg)) :
    Val (ops.Rows ty :: context) (.real .nonneg) :=
  let function : Val (ops.Rows ty :: context) (.arrow ty (.real .nonneg)) :=
    Phrase.weaken (ops.Rows ty) (ch% fun value => test)
  ch% rows ⊢ let evaluate := function
      ops.fold (fun row sofar => row.2 * (evaluate row.1) + sofar) (0 : ℝ≥0) rows

private theorem expectStep_pure (total : ty.total = true) :
    Core.Pure (.lam (.lam (.add rfl
      (.mul rfl (.snd (.var (.tail .head)))
        (.app (.var (.tail (.tail .head))) (.fst (.var (.tail .head)))))
      (.var .head))) :
      Val (.arrow ty (.real .nonneg) :: ops.Rows ty :: context)
        (.arrow (.product ty (.real .nonneg)) (.arrow (.real .nonneg) (.real .nonneg)))) := by
  simp [Core.Pure, Phrase.admitted, total_reads, total]

private theorem expectRows_pure (total : ty.total = true) :
    Core.Pure (.var (.tail .head) : Val (.arrow ty (.real .nonneg) :: ops.Rows ty :: context)
      (ops.Rows ty)) := by
  simp [Core.Pure, Phrase.admitted, ops.total total]

theorem carrierExpect_pure {test : Val (ty :: context) (.real .nonneg)} (total : ty.total = true)
    (testPure : Core.Pure test) : Core.Pure (carrierExpect ops test) := by
  have function : Core.Pure
      (Phrase.weaken (ops.Rows ty) (.lam test : Val context (.arrow ty (.real .nonneg)))) :=
    (Phrase.admitted_rename _ _).trans (by
      simp only [Core.Pure] at testPure
      simp [Phrase.admitted, total_reads, total, testPure])
  exact letIn_pure
    (by simp [total_reads, total]) rfl function
    (ops.fold_pure total rfl (expectStep_pure ops total) rfl (expectRows_pure ops total))

theorem eval_carrierExpect {test : Val (ty :: context) (.real .nonneg)} (total : ty.total = true)
    (testPure : Core.Pure test) (rows : (ops.Rows ty).denote base) (input : Env base context) :
    (carrierExpect ops test).eval base (carrierExpect_pure ops total testPure) (rows, input) =
      NNReal.additiveLaws.listSum ((ops.read rows).map fun row =>
        NNReal.mul row.2 (test.eval base testPure (row.1, input))) := by
  simp only [carrierExpect, phrase_eval, Ty.share, eval_weaken]
  refine (ops.eval_fold total rfl (expectStep_pure ops total) rfl (expectRows_pure ops total)
      _).trans
    ?_
  simp only [phrase_eval, Var.get, BinaryOp.eval, Ty.share]
  induction ops.read rows with
  | nil => exact NNReal.ofRat_zero
  | cons row rest previous =>
      rw [List.foldr_cons, previous]
      rfl

/-- A carrier's rows over any total first-order type, as an integral form. -/
noncomputable def _root_.RePPL.Inference.Exact.Enumerate.ListOps.Carrier.integrals (result : FirstOrder ty)
    (total : ty.total = true) (table : FirstOrder (ops.Rows ty)) : Form.IntegralForm result where
  Table := ops.Rows ty
  table := table
  measure rows := RuntimeTable.measure result.space (ops.read rows)
  expect := carrierExpect ops
  expect_pure := carrierExpect_pure ops total
  expect_eval := fun {_} _environment {_} testPure rows input => by
    rw [eval_carrierExpect ops total testPure rows input, Discrete.lintegral_rows result,
      NNReal.additiveLaws.listSum_map_hom ENNReal.additiveLaws ENNReal.finite rfl (fun _ _ => rfl)]
    exact congrArg ENNReal.additiveLaws.listSum
      (List.map_congr_left fun _ _ => (ENNReal.finite_mul_finite _ _).symm)

end Integrals

end RePPL.Inference.Exact.Enumerate.Walk

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
