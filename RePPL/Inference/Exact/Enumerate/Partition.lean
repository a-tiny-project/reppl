module
import RePPL.Ch.Syntax.EvalSimp
import Probability.Real.Grind

public import RePPL.Inference.Exact.Enumerate.Threshold
public import RePPL.Ch.Carrier.UniformPartition
public import RePPL.Ch.Syntax.Let
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Enumerate.Partition

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Carrier Ch.Syntax Ch.Meaning.Safe.FirstOrder Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction

inductive _root_.RePPL.Inference.Exact.Enumerate.Partition (context : Ctx) (ty : Ty) where
  | leaf (value : {value : Val context ty // Core.Pure value})
  | branch (threshold : {value : Val context (.real .unitInterval) // Core.Pure value})
      (below above : Partition context ty)

variable {context : Ctx} {ty : Ty}

def source : Partition context ty → Val (.real .unitInterval :: context) ty
  | .leaf value => value.1.weaken (.real .unitInterval)
  | .branch threshold below above =>
      .ite (.lt .unitInterval (.var .head) (threshold.1.weaken (.real .unitInterval))) below.source
        above.source

theorem source_pure : (tree : Partition context ty) → Core.Pure tree.source
  | .leaf value => (Phrase.admitted_rename _ _).trans value.2
  | .branch threshold below above => by
      have boundary :=
        (Phrase.admitted_rename threshold.1 (Renaming.weaken (.real .unitInterval))).trans
          threshold.2
      have first := below.source_pure
      have second := above.source_pure
      simp only [Core.Pure] at boundary first second
      simp only [Partition.source, Core.Pure, Phrase.admitted, Ty.total_step, Bool.true_and,
        Phrase.weaken, Phrase.admitted_rename, threshold.2, first, second]

noncomputable def denote (input : Env base context) :
    Partition context ty → UniformPartition.Tree (ty.denote base)
  | .leaf value => .leaf (value.1.eval base value.2 input)
  | .branch threshold below above =>
      .branch (threshold.1.eval base threshold.2 input).val (below.denote input)
        (above.denote input)

theorem source_eval (tree : Partition context ty) (input : Env base context)
    (point : UnitInterval) :
    tree.source.eval base tree.source_pure (point, input) = (tree.denote input).at point := by
  induction tree with
  | leaf value => exact Universe.eval_weaken _ _ _ _ _
  | branch threshold below above first second =>
      simp only [Partition.source, Partition.denote, UniformPartition.Tree.at, phrase_eval, Var.get,
        BinaryOp.eval, Universe.eval_weaken, first, second]
      classical
      have less : base.lt point.val (threshold.1.eval base threshold.2 input).val = true ↔
          Dedekind.lt point.val (threshold.1.eval base threshold.2 input).val := by
        simp only [base, boolIndicator, decide_eq_true_eq]
      cases tested : base.lt point.val (threshold.1.eval base threshold.2 input).val
      · rw [ite_eq_right (fun proof => Bool.false_ne_true (tested.symm.trans (less.mpr proof)))]
      · rw [ite_eq_left (less.mp tested)]

def code (ops : ListOps.Carrier) :
    Partition context ty →
      Val context (.arrow (.real .unitInterval) (.arrow (.real .unitInterval) (Walk.Accum ops ty)))
  | .leaf value =>
      let point := value.1
      ch% fun (lower : 𝕀) (upper : 𝕀) (weight : ℝ≥0) (rows : ops.Rows ty) =>
        ops.cons (point, weight * toNNReal ((upper : ℝ) - (lower : ℝ))) rows
  | .branch threshold below above =>
      let boundary := threshold.1
      let low := below.code ops
      let high := above.code ops
      ch% fun (lower : 𝕀) (upper : 𝕀) (weight : ℝ≥0) (rows : ops.Rows ty) =>
        low lower (if upper < boundary then upper else boundary) weight
          (high (if lower < boundary then boundary else lower) upper weight rows)

theorem code_pure (ops : ListOps.Carrier) (total : ty.total = true) :
    (tree : Partition context ty) → Core.Pure (tree.code ops)
  | .leaf value => by
      let point := value.1
      have rowPure : Core.Pure (ch% lower, upper, weight, rows ⊢
        (point, weight * toNNReal ((upper : ℝ) - (lower : ℝ))) :
        Val (ops.Rows ty :: .real .nonneg :: .real .unitInterval :: .real .unitInterval :: context)
          (.product ty (.real .nonneg))) := by
        simpa only [Core.Pure, Phrase.admitted, Ty.total_step, Bool.true_and, Bool.and_true,
          Phrase.admitted_rename, point] using value.2
      have restPure : Core.Pure (.var .head : Val
        (ops.Rows ty :: .real .nonneg :: .real .unitInterval :: .real .unitInterval :: context)
        (ops.Rows ty)) := ops.total total
      have consed := ops.cons_pure total rowPure restPure
      simpa only [Partition.code, Core.Pure, Phrase.admitted, total_reads, total, ops.total total,
        Bool.true_and] using consed
  | .branch threshold below above => by
      have first := below.code_pure ops total
      have second := above.code_pure ops total
      have boundary := threshold.2
      simp only [Partition.code, Core.Pure, Phrase.admitted, Phrase.admitted_rename, total_reads,
        ops.total total, first, second, boundary, Bool.true_and]

noncomputable def unitMin (first second : UnitInterval) : UnitInterval :=
  match base.lt first.val second.val with
  | true => first
  | false => second

noncomputable def unitMax (first second : UnitInterval) : UnitInterval :=
  match base.lt first.val second.val with
  | true => second
  | false => first

theorem base_lt_iff (first second : Dedekind.selection.Carrier) :
    base.lt first second = true ↔ Dedekind.lt first second := by
  simp only [base, boolIndicator, decide_eq_true_eq]

theorem unitMin_val (first second : UnitInterval) :
    (unitMin first second).val = UniformPartition.smaller first.val second.val := by
  classical
  unfold unitMin UniformPartition.smaller
  cases tested : base.lt first.val second.val
  · rw [ite_eq_right (fun proof => Bool.false_ne_true (tested.symm.trans ((base_lt_iff _ _).mpr proof)))]
  · rw [ite_eq_left ((base_lt_iff _ _).mp tested)]

theorem unitMax_val (first second : UnitInterval) :
    (unitMax first second).val = UniformPartition.larger first.val second.val := by
  classical
  unfold unitMax UniformPartition.larger
  cases tested : base.lt first.val second.val
  · rw [ite_eq_right (fun proof => Bool.false_ne_true (tested.symm.trans ((base_lt_iff _ _).mpr proof)))]
  · rw [ite_eq_left ((base_lt_iff _ _).mp tested)]

theorem eval_code_branch (ops : ListOps.Carrier) (total : ty.total = true)
    (threshold : {value : Val context (.real .unitInterval) // Core.Pure value})
    (below above : Partition context ty) (input : Env base context) (lower upper : UnitInterval)
    (weight : NNReal) (rows : (ops.Rows ty).denote base) :
    ((Partition.branch threshold below above).code ops).eval base
        ((Partition.branch threshold below above).code_pure ops total) input lower upper weight
        rows =
      (below.code ops).eval base (below.code_pure ops total) input lower
        (unitMin upper (threshold.1.eval base threshold.2 input)) weight
        ((above.code ops).eval base (above.code_pure ops total) input
          (unitMax lower (threshold.1.eval base threshold.2 input)) upper weight rows) := by
  simp only [Partition.code, phrase_eval, Ty.share, Var.get, BinaryOp.eval, Phrase.eval_rename,
    JDen.comap, Renaming.eval_skip, Renaming.eval_weaken, unitMin, unitMax]
  cases base.lt upper.val (threshold.1.eval base threshold.2 input).val <;>
    cases base.lt lower.val (threshold.1.eval base threshold.2 input).val <;>
    rfl

theorem code_integral (ops : ListOps.Carrier) (total : ty.total = true) (result : FirstOrder ty)
    (input : Env base context) (test : ty.denote base → ENNReal)
    (measurable : ENNRealMeasurable result.space test) :
    ∀ (tree : Partition context ty) (lower upper : UnitInterval) (weight : NNReal)
      (rows : (ops.Rows ty).denote base),
      lintegral
          (RuntimeTable.measure result.space
            (ops.read
              ((tree.code ops).eval base (tree.code_pure ops total) input lower upper weight rows)))
          test =
        ENNReal.add
          (ENNReal.mul (ENNReal.finite weight)
            ((tree.denote input).integral test lower.val upper.val))
          (lintegral (RuntimeTable.measure result.space (ops.read rows)) test)
  | .leaf value, lower, upper, weight, rows => by
      let point := value.1
      have rowPure : Core.Pure (ch% lower, upper, weight, rows ⊢
        (point, weight * toNNReal ((upper : ℝ) - (lower : ℝ))) :
        Val (ops.Rows ty :: .real .nonneg :: .real .unitInterval :: .real .unitInterval :: context)
          (.product ty (.real .nonneg))) := by
        simpa only [Core.Pure, Phrase.admitted, Ty.total_step, Bool.true_and, Bool.and_true,
          Phrase.admitted_rename, point] using value.2
      have restPure : Core.Pure (.var .head : Val
        (ops.Rows ty :: .real .nonneg :: .real .unitInterval :: .real .unitInterval :: context)
        (ops.Rows ty)) := ops.total total
      simp only [Partition.code, phrase_eval, Ty.share]
      rw [ops.read_cons total rowPure restPure]
      simp only [phrase_eval, Var.get, BinaryOp.eval, Phrase.eval_rename, JDen.comap,
        Renaming.eval_skip, Renaming.eval_weaken]
      change lintegral (Measure.add
        (Measure.smul (ENNReal.finite (NNReal.mul weight (NNReal.ofReal (Dedekind.sub upper.val lower.val))))
          (Measure.dirac result.space (point.eval base value.2 input)))
        (RuntimeTable.measure result.space (ops.read rows))) test = _
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac _ _ measurable,
        ← ENNReal.finite_mul_finite]
      exact congrArg (ENNReal.add · _) (ENNReal.mul_assoc _ _ _)
  | .branch threshold below above, lower, upper, weight, rows => by
      rw [Partition.eval_code_branch ops total]
      have low := below.code_integral ops total result input test measurable lower
        (unitMin upper (threshold.1.eval base threshold.2 input)) weight
        ((above.code ops).eval base (above.code_pure ops total) input
          (unitMax lower (threshold.1.eval base threshold.2 input)) upper weight rows)
      have high := above.code_integral ops total result input test measurable
        (unitMax lower (threshold.1.eval base threshold.2 input)) upper weight rows
      rw [unitMin_val] at low
      rw [unitMax_val] at high
      rw [low, high, ← ENNReal.add_assoc, ← ENNReal.mul_add]
      rfl

def emission (ops : ListOps.Carrier) (tree : Partition context ty) :
    Val context (Walk.Accum ops ty) :=
  let run := tree.code ops
  ch% run (0 : 𝕀) (1 : 𝕀)

theorem emission_pure (ops : ListOps.Carrier) (total : ty.total = true)
    (tree : Partition context ty) : Core.Pure (tree.emission ops) := by
  simpa only [Partition.emission, Core.Pure, Phrase.admitted, Bool.and_true] using tree.code_pure
    ops total

@[trust_claim] theorem emits (ops : ListOps.Carrier) (total : ty.total = true)
    (tree : Partition context ty) :
    Walk.Emits ops (.bind Uniform (.ret tree.source)) (tree.emission ops) := by
  refine ⟨tree.emission_pure ops total, fun environment result => ?_⟩
  let meaning : FirstOrderInterpretation environment result (.bind Uniform (.ret tree.source)) :=
    .bind (a := .real .unitInterval) .uniform (.ret tree.source_pure)
  refine ⟨meaning, fun input weight rows => ?_⟩
  have measured : MeasurableMap (FirstOrder.real .unitInterval).space result.space
      (fun point => tree.source.eval base tree.source_pure (point, input)) := by
    intro set measurable
    have same : Set.preimage (fun point => tree.source.eval base tree.source_pure (point, input))
          set = Set.preimage (tree.denote input).at set := by
      apply Set.ext
      intro point
      rw [Set.preimage, tree.source_eval]
      rfl
    rw [same]
    exact (tree.denote input).measurable result.space measurable
  have kernel := FirstOrderInterpretation.kernel_bind_ret (.real .unitInterval) tree.source_pure
    meaning (.ret tree.source_pure) input measured
  rw [FirstOrderInterpretation.kernel_uniform_apply] at kernel
  apply (Measure.eq_iff_lintegral _ _).mpr
  intro test measurable
  rw [lintegral_add_measure, lintegral_smul_measure, kernel, lintegral_map _ _ _ measurable]
  have same : (fun point => test (tree.source.eval base tree.source_pure (point, input))) =
      (fun point => test ((tree.denote input).at point)) := funext fun point =>
    congrArg test (tree.source_eval input point)
  rw [same, UniformPartition.Tree.lintegral_unit]
  simpa only [Partition.emission, phrase_eval, LiteralForm.denote, Ty.share, base,
    Dedekind.ofRat_zero, Dedekind.ofRat_one] using tree.code_integral ops total result input test
    measurable (⟨Dedekind.zero, Dedekind.le_refl _,
      by real_grind⟩ : UnitInterval)
    (⟨Dedekind.one, by real_grind, Dedekind.le_refl _⟩ : UnitInterval) weight rows

structure PartitionSite (value : Val (.real .unitInterval :: context) ty) where
  tree : Partition context ty
  same : tree.source = value

def partitionLeaf? (value : Val (.real .unitInterval :: context) ty) :
    Option (PartitionSite value) :=
  match found : PartialRenaming.dropHead? value with
  | none => none
  | some body =>
      if pure : Core.Pure body then
        some ⟨.leaf ⟨body, pure⟩, PartialRenaming.weaken_of_dropHead? found⟩
      else none

def partitionFuel? :
    Nat → (value : Val (.real .unitInterval :: context) ty) → Option (PartitionSite value)
  | 0, _ => none
  | fuel + 1, .ite (.lt .unitInterval (.var .head) threshold) below above =>
      match found : PartialRenaming.dropHead? threshold, partitionFuel? fuel below, partitionFuel? fuel above with
      | some boundary, some first, some second =>
          if pure : Core.Pure boundary then
            some ⟨.branch ⟨boundary, pure⟩ first.tree second.tree, by
              have restored := PartialRenaming.weaken_of_dropHead? found
              simp only [Partition.source, first.same, second.same, Phrase.weaken]
              rw [restored]⟩
          else none
      | _, _, _ => none
  | _ + 1, value => partitionLeaf? value

def partitionHeightAlgebra : Phrase.Algebra (fun _ _ _ => Nat) where
  var _ := 0
  unit := 0
  atomEq _ _ _ _ := 0
  indexEq _ _ _ _ := 0
  indexArith _ _ _ _ _ := 0
  literal _ _ := 0
  pair _ _ _ _ := 0
  projectFirst _ _ := 0
  projectSecond _ _ := 0
  inl _ _ := 0
  inr _ _ := 0
  valueSumCases _ _ _ _ _ _ := 0
  lam _ _ := 0
  app _ _ _ _ := 0
  ite _ _ _ _ first second := max first second + 1
  nullary _ := 0
  unary _ _ _ := 0
  binary _ _ _ _ _ := 0
  reduce _ _ _ _ := 0
  tabulate _ _ := 0
  tensorIndex _ _ _ _ := 0
  dotGeneral _ _ _ _ _ _ _ := 0
  scatterAdd _ _ _ _ _ _ _ := 0
  roll _ _ := 0
  unroll _ _ _ := 0
  fold _ _ _ _ _ := 0
  argsNil := 0
  argsCons _ _ _ _ := 0
  thunk _ _ := 0
  ret _ _ := 0
  prim _ _ _ := 0
  lift _ _ := 0
  bind _ _ _ _ := 0
  score _ _ := 0
  sumCases _ _ _ _ _ _ := 0
  superpose _ _ _ := 0
  mem _ _ _ := 0
  memRec _ _ _ _ _ _ := 0
  vmap _ _ _ _ := 0
  force _ _ := 0
  promote _ _ := 0
  fail := 0
  fix _ _ _ _ := 0
  rankFix _ _ _ _ _ _ _ := 0
  foldM _ _ _ _ _ _ := 0
  normalizeTotal _ _ := 0

def partition? (value : Val (.real .unitInterval :: context) ty) : Option (PartitionSite value) :=
  partitionFuel? (Phrase.walk partitionHeightAlgebra value + 1) value

def leaves : Partition context ty → Nat
  | .leaf _ => 1
  | .branch _ below above => leaves below + leaves above

/-- The partition's collector and its row count when collection succeeds. -/
structure UniformBody (ops : ListOps.Carrier) {grade : Grade}
    (body : Code (.real .unitInterval :: context) grade ty) where
  rows : Nat
  result : Walk.Result ops (.bind Uniform body)

def uniformValue (ops : ListOps.Carrier) (value : Val (.real .unitInterval :: context) ty) :
    UniformBody ops (.ret value) :=
  match partition? value with
  | none => ⟨2, Threshold.emitThreshold ops (.bind Uniform (.ret value))⟩
  | some site =>
      ⟨site.tree.leaves, if total : ty.total = true then
        .ok ⟨site.tree.emission ops, by
          have law := site.tree.emits ops total
          rw [site.same] at law
          exact law⟩
      else .error (.notTotal "uniform partition" ty)⟩

def partitionBind (ops : ListOps.Carrier) (value : Val (.real .unitInterval :: context) ty) :
    Walk.Result ops (.bind Uniform (.ret value)) :=
  (uniformValue ops value).result

def grouped? (ops : ListOps.Carrier) {bound : Ty} {grade : Grade}
    (value : Val (.real .unitInterval :: context) bound)
    (first : UniformBody ops (.ret value))
    (tail : Code (bound :: .real .unitInterval :: context) grade ty) :
    Option (UniformBody ops (.bind (.ret value) tail)) := do
  match proof : PartialRenaming.dropSecond? tail with
  | none => none
  | some rest =>
      guard (Ch.Syntax.Let.onlyReturns rest)
      let .ok ⟨code, emits⟩ := Walk.rowsBind ops first.result (Walk.emit ops rest) | none
      return ⟨first.rows, .ok ⟨code, emits.rewrite ops (by
        have law := Meaning.Rewrite.bind_assoc_lawRefines Uniform (.ret value) rest
        rw [PartialRenaming.lift_weaken_of_dropSecond? proof] at law
        exact law)⟩⟩

def UniformBody.ofRewrite (ops : ListOps.Carrier) {grade : Grade}
    {source target : Code (.real .unitInterval :: context) grade ty}
    (site : UniformBody ops target)
    {code : Val (.real .unitInterval :: context) (Walk.Accum ops ty)}
    (following : Walk.Emits ops source code)
    (law : Meaning.Rewrite.LawRefines source target) : UniformBody ops source :=
  ⟨site.rows, do
    let ⟨code, emits⟩ ← site.result
    return ⟨code, emits.of_body_lawRefines ops (.real .unitInterval) following law⟩⟩

/-- Each replaced variable adds the size of its image less one node. Read its
multiplicity under the current substitution to apply the usual let budget. -/
def letFits {scope : Ctx} {bound : Ty} {grade : Grade}
    (sub : Substitution scope context) (value : Val context bound)
    (tail : Code (bound :: scope) grade ty) : Bool :=
  let size := value.size
  if size ≤ 1 then true else
    let before := (tail.subst sub.lift).size
    let after := (tail.subst (sub.push value)).size
    Ch.Syntax.Let.letBudgetFits size ((after - before) / (size - 1))

/-- Preserve a small final substitution. For a longer chain, stop at the
first finite choice that suffices for the remaining returns. The substitution
holds earlier names and the refinement relates the current body to the source. -/
def uniformChain? (ops : ListOps.Carrier) (fuel : Nat) {grade : Grade}
    (source : Code (.real .unitInterval :: context) grade ty)
    {code : Val (.real .unitInterval :: context) (Walk.Accum ops ty)}
    (following : Walk.Emits ops source code) :
    {scope : Ctx} → (body : Code scope grade ty) →
    (sub : Substitution scope (.real .unitInterval :: context)) →
    Meaning.Rewrite.LawRefines source (body.subst sub) → Option (UniformBody ops source)
  | _, .ret value, sub, law =>
      some ((uniformValue ops (value.subst sub)).ofRewrite ops following law)
  | _, .bind (.ret value) tail, sub, law =>
    match fuel with
    | 0 => none
    | n + 1 =>
      let x := value.subst sub
      let terminal := match tail with | .ret _ => true | _ => false
      let group := fun _ => do
        let first := uniformValue ops x
        guard first.result.isOk
        let site ← grouped? ops x first (tail.subst sub.lift)
        return site.ofRewrite ops following law
      let inline := fun _ =>
        if terminal || letFits sub x tail then
          uniformChain? ops n source following tail (sub.push x) (law.trans (by
            have step := Meaning.Rewrite.ret_bind_lawRefines (Meaning.Rewrite.LawRefines.refl x)
              (tail.subst sub.lift)
            rw [Phrase.instantiate, Phrase.subst_comp, Substitution.comp_lift_single] at step
            exact step))
        else none
      if terminal && letFits sub x tail then
        match inline () with
        | some site => if site.result.isOk then some site else group () <|> some site
        | none => group ()
      else group () <|> inline ()
  | _, _, _, _ => none

def uniformBody? (ops : ListOps.Carrier) {grade : Grade}
    (body : Code (.real .unitInterval :: context) grade ty)
    (previous : Option {code // Walk.Emits ops body code} := none) : Option (UniformBody ops body) :=
  match body with
  | .ret value => some (uniformValue ops value)
  | tail => do
      let ⟨_, emits⟩ ← previous <|> do
        guard (Ch.Syntax.Let.onlyReturns tail)
        (Walk.emit ops tail).toOption
      uniformChain? ops tail.size tail emits tail Substitution.id
        (by rw [Phrase.subst_id]; exact .refl _)

def letBind (ops : ListOps.Carrier) {bound : Ty}
    (value : Val (.real .unitInterval :: context) bound)
    (body : Val (bound :: .real .unitInterval :: context) ty) :
    Option (Walk.Result ops (.bind Uniform (.bind (.ret value) (.ret body)))) :=
  (uniformBody? ops (.bind (.ret value) (.ret body))).map (·.result)

def partitionRowsBind (ops : ListOps.Carrier) {first : Ty} {left right : Grade}
    (source : Code context left first) (body : Code (first :: context) right ty)
    (emitted : Walk.Result ops source) (following : Walk.Result ops body) :
    Walk.Result ops (.bind source body) :=
  match source, body with
  | .prim .uniform .argsNil, continuation =>
      match uniformBody? ops continuation following.toOption with
      | some site => site.result
      | none => Threshold.thresholdBind ops _ _ emitted following
  | _, _ => Threshold.thresholdBind ops _ _ emitted following

def partitionAlgebra (ops : ListOps.Carrier) : Phrase.Algebra (Walk.Motive ops) :=
  { Threshold.thresholdAlgebra ops with
    bind := fun source body emitted following =>
      partitionRowsBind ops source body emitted following }

def emitPartition (ops : ListOps.Carrier) {grade : Grade} (source : Code context grade ty) :
    Walk.Result ops source :=
  Phrase.walk (partitionAlgebra ops) source

instance (priority := 501) (ops : ListOps.Carrier) {grade : Grade} (source : Code context grade ty) :
    Walk.Emitted ops source := ⟨emitPartition ops source⟩

instance (priority := default + 2) (ops : ListOps.Carrier) {first : Ty} {left right : Grade}
    {source : Code context left first} {body : Code (first :: context) right ty}
    [emitted : Walk.Emitted ops source] [following : Walk.Emitted ops body] :
    Walk.Emitted ops (.bind source body) :=
  ⟨partitionRowsBind ops source body emitted.result following.result⟩

instance (priority := default) (ops : ListOps.Carrier) {sourceContext : Ctx} {grade : Grade}
    {source : Code sourceContext grade ty}
    (substitution : Substitution sourceContext context) [emitted : Walk.Emitted ops source] :
    Walk.Emitted ops (source.subst substitution) :=
  ⟨Walk.rowsSubst ops substitution emitted.result (emitPartition ops (source.subst substitution))⟩

end RePPL.Inference.Exact.Enumerate.Partition

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
