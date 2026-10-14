import RePPL.Ch.Finite.Recur
import RePPL.Ch.Finite.Sound
import RePPL.Ch.HigherOrder.RecurKernel
import RePPL.Ch.Semantics.Recur
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! # Depth tables are the fuel of the body's kernel reading

A shape the recognizer returns (`HigherOrder.Recur.recognize?`), with its
domain, reconstructs a kernel reading of a recursive body. Its operator
represents the body's reading, and its fuel from zero reaches the body's least
law (`HigherOrder.Recur.bodyLeastKernel`). That least law exists at either
grade, before anything is known about termination.

One depth of the walker is one step of that operator at the walker's input,
given only the previous depth at the captured input (`recurStepTable?_op`). So
`recurTable? body γ depth` is the operator's fuel at depth `depth`
(`recurTable?_fuel`), and every depth's table sits below the least law at `γ`
(`recurTable?_le`). A table is never normalized. It is the least law at `γ`
only through a proof: a depth whose next depth gives the same table
(`recurTable?_exact_of_stable`), or, when the least law has mass one there, a
total that denotes one (`recurTable?_exact_of_total`, with the missing mass in
`recurTable?_residual`). The same statements hold at an interpretation of the
recursion through `kernel_recur_view` (the `_kernel` forms). At the guarded loop
the depth tables are the retry's accepted tables (`recurTable?_loopBody`), and
`loopShape` is the loop body's shape.
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite

open RePPL.Ch.Semantics
open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Probability

/-- A table's total mass is the mass its measure gives the whole space. -/
@[trust_claim] theorem embedTable_univ {ty : Ty} (evidence : FirstOrder ty) (table : Table (ty.denote base)) :
    embedTable evidence table Set.univ = ENNReal.finite table.total.denote := by
  unfold embedTable
  rw [Table.toMeasure_univ, Table.total_map]

/-- A phrase that names the recursive binder keeps it under the drop. -/
theorem renameOption_none_of_named {context current : Ctx} {grade : Grade} {ty : Ty}
    {scope : HigherOrder.Recur.Scope context grade ty current} {judgment : Judgment}
    {phrase : Phrase current judgment} (named : scope.omits phrase = false) :
    renameOption phrase scope.drop = none := by
  cases found : renameOption phrase scope.drop with
  | none => rfl
  | some _ =>
      have omitted : scope.omits phrase = true := congrArg Option.isSome found
      exact Bool.noConfusion (omitted.symm.trans named)

/-- The root scope drops the binder as the walker does. -/
theorem root_drop (context : Ctx) (grade : Grade) (ty : Ty) :
    @Eq (PartialRenaming (.thunk grade ty :: context) context)
      (HigherOrder.Recur.Scope.root context grade ty).drop dropping := by
  funext value boundVar
  cases boundVar <;> rfl

/-- One depth of the walker is one step of the reading's operator at every
input whose capture is `γ`, given any approximant that is the previous table
at `γ`. -/
@[trust_claim] theorem recurStepTable?_op {context : Ctx} {grade : Grade} {ty : Ty}
    {evidence : FirstOrderContext context} {o : FirstOrder ty}
    (slot : (HigherOrder.space (.thunk grade ty)).Carrier) (γ : Env base context)
    (previous : Table (ty.denote base)) (q : Kernel.Certified evidence.space o.space)
    (called : q.kernel (embedEnv evidence γ) = embedTable o previous)
    {current : Ctx} {scope : HigherOrder.Recur.Scope context grade ty current}
    {inner : FirstOrderContext scope.erased} {built : HigherOrder.Recur.Built scope inner}
    {childGrade : Grade} {childTy : Ty} {code : Code current childGrade childTy}
    {out : FirstOrder childTy} (shape : HigherOrder.Recur.Shape evidence o built code out) :
    (domain : shape.Domain) → ∀ (exact : Env base scope.erased),
      built.captureRaw (embedEnv inner exact) = embedEnv evidence γ →
        ∀ {table : Table (childTy.denote base)},
          (recurStepTable? previous scope.drop scope.again code exact : Option _) = some table →
            ((shape.reconstruct domain).op slot q).kernel (embedEnv inner exact) =
              embedTable out table := by
  induction shape with
  | @independent current scope inner built childGrade childTy code out dropped found =>
      intro domain exact _ table stepFound
      rw [recurStepTable?_closed previous _ _ _ exact found] at stepFound
      refine (HigherOrder.Recur.KernelRead.op_independent_apply slot built out _ _ q _).trans ?_
      rw [built.dropped_interpret_at found domain _ slot, ← HigherOrder.lawMeasure_eq]
      exact sound_law inner out dropped domain stepFound
  | @call current scope inner built =>
      intro _ exact captured table stepFound
      have mentions : renameOption (Code.force (Val.var scope.again)) scope.drop = none := by
        show Phrase.force <$> (Phrase.var <$> scope.drop scope.again) = none
        rw [scope.dropAgain]
        rfl
      rw [recurStepTable?_force previous _ _ _ exact mentions, callTable?_again] at stepFound
      cases stepFound
      refine (HigherOrder.Recur.KernelRead.op_call_apply slot built q _).trans ?_
      rw [captured]
      exact called
  | @bind current scope inner built first childTy left right source body firstOut out named
      sourceShape bodyShape sourceIH bodyIH =>
      intro domain exact captured table stepFound
      rw [recurStepTable?_bind previous _ _ _ _ exact (renameOption_none_of_named named)]
        at stepFound
      obtain ⟨sourceTable, sourceFound, bound⟩ := Option.bind_eq_some_iff.mp stepFound
      obtain ⟨kernel, rows, rfl⟩ := bindTable?_rows _ _ bound
      dsimp only [HigherOrder.Recur.Shape.reconstruct]
      rw [HigherOrder.Recur.KernelRead.op_bind, HigherOrder.Recur.bindKernel_apply,
        sourceIH (And.left domain) exact captured sourceFound]
      unfold embedTable
      symm
      exact Table.toMeasure_bind_of_rows sourceTable (embed firstOut) kernel (embed out) _
        fun row member =>
          (bodyIH (And.right domain) (row.1, exact) captured (rows row member)).symm
  | @cases current scope inner built left right childTy childGrade scrutinee first second sumOut
      out named erased found pure firstShape secondShape firstIH secondIH =>
      intro domain exact captured table stepFound
      have mentions := renameOption_none_of_named named
      cases accepted : accepts erased pure exact
      · rw [recurStepTable?_sumCases_of_refused previous _ _ _ _ _ exact mentions found pure
          accepted] at stepFound
        cases stepFound
      rw [recurStepTable?_sumCases previous _ _ _ _ _ exact mentions found pure accepted]
        at stepFound
      refine (HigherOrder.Recur.KernelRead.op_cases_apply (sumOut := sumOut) slot built named _ _
        _ _ q (embedEnv inner exact)).trans ?_
      have selected : ∀ interpretable, HigherOrder.toAtomic sumOut (HigherOrder.interpret scrutinee
          interpretable (built.encode slot (embedEnv inner exact))) =
          embed sumOut (erased.eval base pure exact) := by
        intro interpretable
        rw [built.dropped_interpret_at found (HigherOrder.Interpretable.of_pure pure) _ slot]
        exact (eval_value_related erased pure exact _ (InputsRelated.embed inner exact)
          accepted).toAtomic sumOut
      unfold HigherOrder.Recur.Built.select
      rw [selected]
      split at stepFound
      · rename_i value evaluated
        rw [evaluated]
        show Kernel.copair _ _ (Sum.inl (embed sumOut.sum_left value, embedEnv inner exact)) = _
        rw [Kernel.copair_inl]
        exact firstIH (And.left domain) (value, exact) captured stepFound
      · rename_i value evaluated
        rw [evaluated]
        show Kernel.copair _ _ (Sum.inr (embed sumOut.sum_right value, embedEnv inner exact)) = _
        rw [Kernel.copair_inr]
        exact secondIH (And.right domain) (value, exact) captured stepFound

/-- The depth-`depth` table is the operator's fuel at depth `depth`, at `γ`. -/
@[trust_claim] theorem recurTable?_fuel {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} {result : FirstOrder ty} {body : Code (.thunk grade ty :: context) grade ty}
    (shape : HigherOrder.Recur.Shape environment result (HigherOrder.Recur.Built.root environment)
      body result)
    (domain : shape.Domain) (slot : (HigherOrder.space (.thunk grade ty)).Carrier)
    (γ : Env base context) :
    (depth : Nat) → {table : Table (ty.denote base)} → recurTable? body γ depth = some table →
      (Kernel.Certified.fuel ((shape.reconstruct domain).op slot) depth).kernel
          (embedEnv environment γ) =
        embedTable result table
  | 0, _, found => by
      cases found
      rfl
  | depth + 1, _, found => by
      obtain ⟨previous, previousFound, stepFound⟩ := Option.bind_eq_some_iff.mp found
      exact recurStepTable?_op slot γ previous _
        (recurTable?_fuel shape domain slot γ depth previousFound) shape domain γ rfl
        ((congrArg (fun drop : PartialRenaming (.thunk grade ty :: context) context =>
          (recurStepTable? previous drop .head body γ : Option _)) (root_drop context grade ty)).trans
          stepFound)

/-- Every depth's table is at most the body's least law at `γ`. -/
@[trust_claim] theorem recurTable?_le {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} {result : FirstOrder ty} {body : Code (.thunk grade ty :: context) grade ty}
    (shape : HigherOrder.Recur.Shape environment result (HigherOrder.Recur.Built.root environment)
      body result)
    (domain : shape.Domain) (slot : (HigherOrder.space (.thunk grade ty)).Carrier)
    (γ : Env base context) {depth : Nat} {table : Table (ty.denote base)}
    (found : recurTable? body γ depth = some table)
    {region : Set (ty.denote Semantics.base)} (measurable : result.space.Measurable region) :
    ENNReal.le (embedTable result table region)
      ((HigherOrder.Recur.bodyLeastKernel (shape.reconstruct domain) slot).kernel
        (embedEnv environment γ) region) := by
  obtain ⟨_, rep⟩ := (shape.reconstruct domain).represents slot
  rw [show (HigherOrder.Recur.bodyLeastKernel (shape.reconstruct domain) slot).kernel
      (embedEnv environment γ) region = _ from rep.least_apply _ measurable,
    ← recurTable?_fuel shape domain slot γ depth found]
  exact ENNReal.le_iSup (fun count => (Kernel.Certified.fuel ((shape.reconstruct domain).op slot)
    count).kernel (embedEnv environment γ) region) depth

/-- A depth whose next depth gives the same table is the body's least law at
`γ`, at either grade. -/
@[trust_claim] theorem recurTable?_exact_of_stable {context : Ctx}
    {environment : FirstOrderContext context} {grade : Grade} {ty : Ty} {result : FirstOrder ty}
    {body : Code (.thunk grade ty :: context) grade ty}
    (shape : HigherOrder.Recur.Shape environment result (HigherOrder.Recur.Built.root environment)
      body result)
    (domain : shape.Domain) (slot : (HigherOrder.space (.thunk grade ty)).Carrier)
    (γ : Env base context) (depth : Nat) {table : Table (ty.denote base)}
    (first : recurTable? body γ depth = some table)
    (stable : recurTable? body γ (depth + 1) = some table) :
    (HigherOrder.Recur.bodyLeastKernel (shape.reconstruct domain) slot).kernel
        (embedEnv environment γ) =
      embedTable result table := by
  have step := stable
  rw [show recurTable? body γ (depth + 1) = (recurTable? body γ depth).bind _ from rfl, first]
    at step
  have later : ∀ extra, recurTable? body γ (depth + extra) = some table := by
    intro extra
    induction extra with
    | zero => exact first
    | succ extra induction =>
        show (recurTable? body γ (depth + extra)).bind _ = _
        rw [induction]
        exact step
  obtain ⟨_, rep⟩ := (shape.reconstruct domain).represents slot
  apply Measure.ext
  intro region measurable
  rw [show (HigherOrder.Recur.bodyLeastKernel (shape.reconstruct domain) slot).kernel
      (embedEnv environment γ) region = _ from rep.least_apply _ measurable]
  apply ENNReal.le_antisymm
  · apply ENNReal.iSup_le
    intro count
    rw [← recurTable?_fuel shape domain slot γ (depth + count) (later count), Nat.add_comm depth count]
    exact HigherOrder.Recur.fuel_monotone (shape.reconstruct domain) slot count depth _ region
      measurable
  · rw [← recurTable?_fuel shape domain slot γ depth first]
    exact ENNReal.le_iSup (fun count => (Kernel.Certified.fuel ((shape.reconstruct domain).op slot)
      count).kernel (embedEnv environment γ) region) depth

/-- Where the body's least law has mass one at `γ`, the table's mass is at
most one, and the least law's mass beyond it is one minus the total's real,
exactly. -/
@[trust_claim] theorem recurTable?_residual {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} {result : FirstOrder ty} {body : Code (.thunk grade ty :: context) grade ty}
    (shape : HigherOrder.Recur.Shape environment result (HigherOrder.Recur.Built.root environment)
      body result)
    (domain : shape.Domain) (slot : (HigherOrder.space (.thunk grade ty)).Carrier)
    (γ : Env base context)
    (whole : (HigherOrder.Recur.bodyLeastKernel (shape.reconstruct domain) slot).kernel
      (embedEnv environment γ) Set.univ = ENNReal.one)
    {depth : Nat} {table : Table (ty.denote base)} (found : recurTable? body γ depth = some table) :
    ENNReal.le (ENNReal.finite table.total.denote) ENNReal.one ∧
      ENNReal.sub ((HigherOrder.Recur.bodyLeastKernel (shape.reconstruct domain) slot).kernel
          (embedEnv environment γ) Set.univ) (embedTable result table Set.univ) =
        ENNReal.sub ENNReal.one (ENNReal.finite table.total.denote) := by
  have below := recurTable?_le shape domain slot γ found result.space.univ
  rw [whole, embedTable_univ] at below
  rw [whole, embedTable_univ]
  exact ⟨below, rfl⟩

/-- Where the body's least law has mass one at `γ`, a table whose total
denotes one is that least law. -/
@[trust_claim] theorem recurTable?_exact_of_total {context : Ctx}
    {environment : FirstOrderContext context} {grade : Grade} {ty : Ty} {result : FirstOrder ty}
    {body : Code (.thunk grade ty :: context) grade ty}
    (shape : HigherOrder.Recur.Shape environment result (HigherOrder.Recur.Built.root environment)
      body result)
    (domain : shape.Domain) (slot : (HigherOrder.space (.thunk grade ty)).Carrier)
    (γ : Env base context)
    (whole : (HigherOrder.Recur.bodyLeastKernel (shape.reconstruct domain) slot).kernel
      (embedEnv environment γ) Set.univ = ENNReal.one)
    {depth : Nat} {table : Table (ty.denote base)} (found : recurTable? body γ depth = some table)
    (one : table.total.denote = NNReal.one) :
    (HigherOrder.Recur.bodyLeastKernel (shape.reconstruct domain) slot).kernel
        (embedEnv environment γ) =
      embedTable result table := by
  have least : Measure.IsProbability
      ((HigherOrder.Recur.bodyLeastKernel (shape.reconstruct domain) slot).kernel
        (embedEnv environment γ)) := ⟨whole⟩
  have represented : Measure.IsProbability (embedTable result table) := by
    constructor
    rw [embedTable_univ, one]
    rfl
  apply Measure.ext
  intro region measurable
  apply ENNReal.le_antisymm _ (recurTable?_le shape domain slot γ found measurable)
  have outside := result.space.complement measurable
  rw [← Set.complement_complement region, least.apply_complement outside,
    represented.apply_complement outside]
  exact ENNReal.sub_le_sub_left (recurTable?_le shape domain slot γ found outside) ENNReal.one

/-! ### At an interpretation of the recursion

A recursion's kernel is its body's least law through the root view
(`FirstOrderInterpretation.kernel_recur_view`), at the law the recursion
itself gives at the input. -/

section Interpreted

variable {context : Ctx} {environment : FirstOrderContext context} {grade : Grade} {ty : Ty}
  {result : FirstOrder ty} {body : Code (.thunk grade ty :: context) grade ty}

/-- The law `recur body` gives at `γ`, held at the binder. -/
noncomputable abbrev heldAt (i : HigherOrder.FirstOrderInterpretation environment result (.recur body))
    (γ : Env base context) : (HigherOrder.space (.thunk grade ty)).Carrier :=
  HigherOrder.interpret (.recur body) i.interpretable
    (HigherOrder.ofAtomicEnvironmentHom environment (embedEnv environment γ))

/-- Every depth's table is at most the recursion's kernel at `γ`. -/
@[trust_claim] theorem recurTable?_le_kernel
    (i : HigherOrder.FirstOrderInterpretation environment result (.recur body))
    (shape : HigherOrder.Recur.Shape environment result (HigherOrder.Recur.Built.root environment)
      body result)
    (domain : shape.Domain) (γ : Env base context) {depth : Nat} {table : Table (ty.denote base)}
    (found : recurTable? body γ depth = some table)
    {region : Set (ty.denote Semantics.base)} (measurable : result.space.Measurable region) :
    ENNReal.le (embedTable result table region) (i.kernel (embedEnv environment γ) region) := by
  rw [HigherOrder.FirstOrderInterpretation.kernel_recur_view i (heldAt i γ)]
  exact recurTable?_le shape domain (heldAt i γ) γ found measurable

/-- A depth whose next depth gives the same table is the recursion's kernel at
`γ`. -/
@[trust_claim] theorem recurTable?_exact_of_stable_kernel
    (i : HigherOrder.FirstOrderInterpretation environment result (.recur body))
    (shape : HigherOrder.Recur.Shape environment result (HigherOrder.Recur.Built.root environment)
      body result)
    (domain : shape.Domain) (γ : Env base context) (depth : Nat) {table : Table (ty.denote base)}
    (first : recurTable? body γ depth = some table)
    (stable : recurTable? body γ (depth + 1) = some table) :
    i.kernel (embedEnv environment γ) = embedTable result table := by
  rw [HigherOrder.FirstOrderInterpretation.kernel_recur_view i (heldAt i γ)]
  exact recurTable?_exact_of_stable shape domain (heldAt i γ) γ depth first stable

/-- Where the recursion's kernel has mass one at `γ`, a table whose total
denotes one is that kernel. -/
@[trust_claim] theorem recurTable?_exact_of_total_kernel
    (i : HigherOrder.FirstOrderInterpretation environment result (.recur body))
    (shape : HigherOrder.Recur.Shape environment result (HigherOrder.Recur.Built.root environment)
      body result)
    (domain : shape.Domain) (γ : Env base context)
    (whole : i.kernel (embedEnv environment γ) Set.univ = ENNReal.one)
    {depth : Nat} {table : Table (ty.denote base)} (found : recurTable? body γ depth = some table)
    (one : table.total.denote = NNReal.one) :
    i.kernel (embedEnv environment γ) = embedTable result table := by
  rw [HigherOrder.FirstOrderInterpretation.kernel_recur_view i (heldAt i γ)] at whole ⊢
  exact recurTable?_exact_of_total shape domain (heldAt i γ) γ whole found one

end Interpreted

/-! ### The guarded loop -/

/-- The loop body's shape: the attempt, independent of the loop, then a case
split on its outcome that calls on a rejection and returns an accepted value. -/
noncomputable def loopShape {context : Ctx} {ty : Ty} (environment : FirstOrderContext context)
    (result : FirstOrder ty) (attempt : context ⊢ Prob (Option ty)) (total : ty.total = true) :
    HigherOrder.Recur.Shape environment result
      (HigherOrder.Recur.Built.root (grade := .prob) environment) (Code.loopBody attempt) result :=
  .bind (HigherOrder.Recur.Built.root environment) (firstOut := .sum .unit result)
    (HigherOrder.Recur.Scope.omits_bind _ _ _ (by rfl))
    (.independent _ (.sum .unit result) (dropped := attempt)
      ((congrArg (fun drop : PartialRenaming (Code.loopThunk ty :: context) context =>
        renameOption (attempt.weaken (Code.loopThunk ty)) drop) (root_drop context .prob ty)).trans
        ((dropHead?_eq _).symm.trans (Semantics.Finite.dropHead?_weaken attempt))))
    (.cases ((HigherOrder.Recur.Built.root environment).cons (.sum .unit result))
      (sumOut := .sum .unit result) (by rfl) (erased := .var .head) rfl
      (by simp [Pure, Phrase.admitted, Ty.total, total]) (.call _)
      (.independent _ result (dropped := .ret (.var .head)) rfl))

/-- The loop body's domain is the attempt's interpretation. -/
@[trust_claim] theorem loopShape_domain {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (attempt : context ⊢ Prob (Option ty)) (total : ty.total = true)
    (interpretable : HigherOrder.Interpretable attempt) :
    (loopShape environment result attempt total).Domain :=
  ⟨interpretable, trivial, trivial⟩

/-- At the guarded loop the depth tables are the accepted tables of the retry
over the attempt's table, `Table.acceptedWithin`, at a payload type the checker
reads in full. `table?_retry` gives the retry's own table, `retryWithin`, and
`Table.integral_retryWithin` relates the two. -/
@[trust_claim] theorem recurTable?_loopBody {context : Ctx} {ty : Ty}
    (attempt : context ⊢ Prob (Option ty)) (total : ty.total = true)
    (finite : tabular ty = true) (environment : Env base context)
    {outcomes : Table (Unit ⊕ ty.denote base)}
    (found : table? attempt environment = some outcomes) :
    (count : Nat) →
      recurTable? (Code.loopBody attempt) environment count =
        some (Table.acceptedWithin outcomes count)
  | 0 => rfl
  | count + 1 => by
      show (recurTable? (Code.loopBody attempt) environment count).bind _ = _
      rw [recurTable?_loopBody attempt total finite environment found count,
        Table.acceptedWithin.eq_2]
      show (recurStepTable? (Table.acceptedWithin outcomes count) dropping .head
        (Code.loopBody attempt) environment : Option _) = _
      have bodyOpen : renameOption (Code.loopBody attempt) dropping = none := by
        simp [Code.loopBody, renameOption, dropping, PartialRenaming.lift,
          option_apply_none, option_none_apply]
      have attemptClosed :
          renameOption (attempt.weaken (Code.loopThunk ty)) dropping = some attempt :=
        (dropHead?_eq _).symm.trans (Semantics.Finite.dropHead?_weaken attempt)
      have branchOpen : renameOption
          (Code.sumCases (Val.var .head) (Code.force (Val.var (.tail (.tail .head))))
            (Code.ret (Val.var .head)) :
            (context, Code.loopThunk ty, Option ty) ⊢ Prob ty)
          (PartialRenaming.lift dropping) = none := by
        simp [renameOption, dropping, PartialRenaming.lift, option_apply_none,
          option_none_apply]
      have scrutinee : Pure (Val.var (context := Ty.sum .unit ty :: context) .head) := by
        simp [Pure, Phrase.admitted, Ty.total, total]
      have payload : Pure (Val.var (context := ty :: Ty.sum .unit ty :: context) .head) := by
        simp [Pure, Phrase.admitted, total]
      refine (recurStepTable?_bind (Table.acceptedWithin outcomes count) dropping .head
        (attempt.weaken (Code.loopThunk ty)) _ environment bodyOpen).trans ?_
      refine (congrArg (fun source => Option.bind source _)
        ((recurStepTable?_closed _ _ _ _ environment attemptClosed).trans found)).trans ?_
      refine bindTable?_of_rows outcomes _ _ fun row _ => ?_
      obtain ⟨outcome, _⟩ := row
      cases outcome with
      | inl rejected =>
          refine (recurStepTable?_sumCases (context := Ty.sum .unit ty :: context) _ _ _ _ _ _
            (Sum.inl rejected, environment) branchOpen rfl scrutinee rfl).trans ?_
          have callOpen : renameOption
              (Code.force (Val.var (.tail (.tail .head))) :
                (context, Code.loopThunk ty, Option ty, Unit) ⊢ Prob ty)
              (PartialRenaming.lift (PartialRenaming.lift dropping)) = none := by
            simp [renameOption, dropping, PartialRenaming.lift]
          exact (recurStepTable?_force _ _ _ _ _ callOpen).trans (callTable?_again _ _)
      | inr value =>
          refine (recurStepTable?_sumCases (context := Ty.sum .unit ty :: context) _ _ _ _ _ _
            (Sum.inr value, environment) branchOpen rfl scrutinee
            (accepts_of_full rfl (Cert.full_trusted ty finite value))).trans ?_
          exact (recurStepTable?_closed _ _ _ _ _ rfl).trans
            (table?_ret _ payload _
              (accepts_of_full rfl (Cert.full_trusted ty finite value)))

end RePPL.Ch.Finite
