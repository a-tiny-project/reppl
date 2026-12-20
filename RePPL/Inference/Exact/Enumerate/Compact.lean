module
import RePPL.Ch.Meaning.Safe.TacticAttr
import RePPL.Ch.Syntax.EvalSimp
meta import Trust.Claim

public import RePPL.Ch.Surface
public import RePPL.Inference.Exact.RuntimeTable
public import RePPL.Inference.Exact.Enumerate.ListOps
public import RePPL.Inference.Exact.Enumerate.Listed
public import RePPL.Inference.Exact.Enumerate.Superpose
public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Ch.Meaning.Fold.Kernel
public import RePPL.Ch.Meaning.Safe.Promote
public import RePPL.Inference.Exact.Enumerate.Equality
public import RePPL.Inference.Exact.Enumerate.Merged
public import RePPL.Inference.Exact.Enumerate.Compact.Sort
public import RePPL.Ch.Meaning.Memo.Keys
public import RePPL.Ch.Syntax.Countable
public import RePPL.Ch.Syntax.KeyCompare
public import RePPL.Ch.Syntax.Binding.Share
import RePPL.Distributions.Normal.LogDensity

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Enumerate.Compact

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Meaning.FirstOrder.MemoCache Ch.Meaning.FirstOrder.MemoProduct Ch.Meaning.FirstOrder.ProductRead Ch.Meaning.FirstOrder.Values Ch.Meaning.Fix.StateLoop Ch.Meaning.Fold.Rule Ch.Meaning.Measurable.Evidence Ch.Meaning.Retry.BoundedAttempt Ch.Meaning.Retry.Kernel Ch.Meaning.Retry.Rule Ch.Meaning.Retry.Within Ch.Meaning.Retry.WithinKernel Ch.Meaning.Rewrite Ch.Meaning.Safe Ch.Meaning Ch.Meaning.Safe.Cast Ch.Meaning.Safe.Compare Ch.Meaning.Safe.Equations Ch.Meaning.Safe.FirstOrder Ch.Meaning.Safe.List Ch.Meaning.Safe.Meaning Ch.Meaning.Safe.Normalize Ch.Meaning.Safe.Promote Ch.Meaning.Safe.Region Ch.Meaning.Safe.Relation Ch.Meaning.Safe.Rules Ch.Meaning.Safe.Substitution Ch.Meaning.Safe.TacticAttr Ch.Meaning.Safe.Values Ch.Meaning.Space.Atoms Ch.Meaning.Space.Countable Ch.Meaning.Space.Laws Ch.Meaning.Space.Memo Ch.Meaning.Space.Monad Ch.Meaning.Space.Operations Ch.Meaning.Space.Primitive Ch.Meaning.Space.Relation Ch.Meaning.Space.Renaming Ch.Meaning.Space.Support Ch.Meaning.Space.Tensor Ch.Meaning.Space.Traversal Ch.Meaning.Space.Types Ch.Meaning.Space.Values Ch.Surface.Derived.BoundedAttempt Ch.Surface.Derived.Fold Ch.Surface.Derived.Retry Ch.Surface.Derived.RetryWithin Ch.Meaning.Space.Comparison Probability.Measure Probability.Real

variable {context : Ctx} {ty : Ty}

private theorem consValue_admitted {context : Ctx} {element : Ty} (head : Val context element)
    (tail : Val context (.list element)) :
    (Val.listCons head tail).admitted = (head.admitted && tail.admitted) :=
  Bool.eq_iff_iff.mpr
    ((Surface.Derived.List.consValue_pure_iff head tail).trans Bool.and_eq_true_iff.symm)

noncomputable def gather (same : ty.denote base → ty.denote base → Bool) (point : ty.denote base)
    (weight : NNReal) : List (ty.denote base × NNReal) → NNReal × List (ty.denote base × NNReal)
  | [] => (weight, [])
  | row :: rest =>
      let tail := gather same point weight rest
      if same point row.1 then (NNReal.add row.2 tail.1, tail.2) else (tail.1, row :: tail.2)

noncomputable def insert (same : ty.denote base → ty.denote base → Bool)
    (row : ty.denote base × NNReal) (rest : List (ty.denote base × NNReal)) :
    List (ty.denote base × NNReal) :=
  let held := gather same row.1 row.2 rest
  (row.1, held.1) :: held.2

noncomputable def compact (same : ty.denote base → ty.denote base → Bool)
    (rows : List (ty.denote base × NNReal)) : List (ty.denote base × NNReal) :=
  rows.foldr (insert same) []

theorem measure_insert (space : Space (ty.denote base))
    (same : ty.denote base → ty.denote base → Bool)
    (sound : ∀ left right, same left right = true → left = right) (row : ty.denote base × NNReal)
    (rest : List (ty.denote base × NNReal)) :
    RuntimeTable.measure space (insert same row rest) =
      Measure.add (Measure.smul (ENNReal.finite row.2) (Measure.dirac space row.1))
        (RuntimeTable.measure space rest) := by
  induction rest with
  | nil => rfl
  | cons current rest previous =>
      change Measure.add (Measure.smul (ENNReal.finite (gather same row.1 row.2 rest).1)
        (Measure.dirac space row.1)) (RuntimeTable.measure space (gather same row.1 row.2 rest).2) =
          Measure.add (Measure.smul (ENNReal.finite row.2) (Measure.dirac space row.1))
            (RuntimeTable.measure space rest) at previous
      simp only [RuntimeTable.measure] at previous
      unfold insert
      simp only [gather]
      split
      next equal =>
        dsimp only [Prod.fst, Prod.snd]
        have points := sound _ _ equal
        change Measure.add (Measure.smul (ENNReal.finite (NNReal.add current.2 _)) _) _ =
          Measure.add _ (Measure.add (Measure.smul (ENNReal.finite current.2) _) _)
        rw [← points, show ENNReal.finite (NNReal.add current.2 _) =
            ENNReal.add (ENNReal.finite current.2) (ENNReal.finite _) from rfl,
          ← Merged.smul_add_scales,
          Measure.add_assoc, previous, ← Measure.add_assoc,
          Measure.add_comm (Measure.smul (ENNReal.finite current.2) _), Measure.add_assoc]
      next different =>
        dsimp only [Prod.fst, Prod.snd]
        change Measure.add (Measure.smul (ENNReal.finite (gather same row.1 row.2 rest).1) _)
            (Measure.add (Measure.smul (ENNReal.finite current.2) _) _) =
          Measure.add _ (Measure.add (Measure.smul (ENNReal.finite current.2) _) _)
        rw [← Measure.add_assoc,
          Measure.add_comm (Measure.smul (ENNReal.finite (gather same row.1 row.2 rest).1) _),
          Measure.add_assoc, previous, ← Measure.add_assoc,
          Measure.add_comm (Measure.smul (ENNReal.finite current.2) _), Measure.add_assoc]

@[trust_claim] theorem measure_compact (space : Space (ty.denote base))
    (same : ty.denote base → ty.denote base → Bool)
    (sound : ∀ left right, same left right = true → left = right)
    (rows : List (ty.denote base × NNReal)) :
    RuntimeTable.measure space (compact same rows) = RuntimeTable.measure space rows := by
  induction rows with
  | nil => rfl
  | cons row rest previous =>
      change RuntimeTable.measure space (insert same row (compact same rest)) = _
      rw [measure_insert space same sound, previous]
      rfl

abbrev Gathered (ty : Ty) : Ty := .product (.real .nonneg) (RuntimeTable.Entries ty)

def gatherCode (equality : Equality ty) (point : Val context (.product ty (.real .nonneg)))
    (rows : Val context (RuntimeTable.Entries ty)) : Val context (Gathered ty) :=
  let same := equality.same
    (Val.fst ((point.weaken (.product ty (.real .nonneg))).weaken (Gathered ty)))
    (ch% current, held ⊢ current.1 : Val (Gathered ty :: .product ty (.real .nonneg) :: context) ty)
  ch% foldr (fun (current : ty × ℝ≥0) => fun (held : Gathered ty) =>
      if same then (current.2 + held.1, held.2) else (held.1, current :: held.2))
    (point.2, ([] : List (ty × ℝ≥0))) rows

theorem gatherCode_pure (equality : Equality ty) (total : ty.total = true)
    {point : Val context (.product ty (.real .nonneg))}
    {rows : Val context (RuntimeTable.Entries ty)} (pointPure : Syntax.Core.Pure point)
    (rowsPure : Syntax.Core.Pure rows) : Syntax.Core.Pure (gatherCode equality point rows) := by
  have same :=
    equality.pure
      (left := Val.fst ((point.weaken (.product ty (.real .nonneg))).weaken (Gathered ty)))
      (right := (ch% current, held ⊢ current.1 : Val
        (Gathered ty :: .product ty (.real .nonneg) :: context) ty))
      (by
        simpa [Syntax.Core.Pure, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename,
          total_reads, total] using pointPure)
      (by simp [Syntax.Core.Pure, Phrase.admitted, total_reads, total])
  apply Surface.Derived.List.foldValue_pure
  · simp only [Syntax.Core.Pure] at same ⊢
    simp [Phrase.admitted, total_reads, total, same, consValue_admitted]
  · have nil :=
      Surface.Derived.List.nilValue_pure (context := context)
        (element := .product ty (.real .nonneg)) (by simp [total_reads, total])
    simp only [Syntax.Core.Pure] at nil pointPure ⊢
    simp [Phrase.admitted, pointPure, nil, total_reads, total]
  · exact rowsPure

def insertCode (equality : Equality ty) (row : Val context (.product ty (.real .nonneg)))
    (rows : Val context (RuntimeTable.Entries ty)) : Val context (RuntimeTable.Entries ty) :=
  let gathered := gatherCode equality (.var .head) (rows.weaken (.product ty (.real .nonneg)))
  ch% let point := row
      let held := gathered
      (point.1, held.1) :: held.2

theorem insertCode_pure (equality : Equality ty) (total : ty.total = true)
    {row : Val context (.product ty (.real .nonneg))} {rows : Val context (RuntimeTable.Entries ty)}
    (rowPure : Syntax.Core.Pure row) (rowsPure : Syntax.Core.Pure rows) :
    Syntax.Core.Pure (insertCode equality row rows) := by
  have body := gatherCode_pure equality total
    (point := (.var .head : Val (.product ty (.real .nonneg) :: context)
      (.product ty (.real .nonneg))))
    (rows := rows.weaken (.product ty (.real .nonneg)))
    (by simp [Syntax.Core.Pure, Phrase.admitted, total_reads, total])
    ((Phrase.admitted_rename _ _).trans rowsPure)
  simp only [Syntax.Core.Pure] at rowPure body ⊢
  simp [insertCode, Phrase.admitted, total_reads, total, rowPure, body, consValue_admitted]

noncomputable def semanticSame (left right : ty.denote base) : Bool := by
  classical
  exact decide (left = right)

theorem semanticSame_iff (left right : ty.denote base) :
    semanticSame left right = true ↔ left = right := by
  classical
  simp only [semanticSame, decide_eq_true_eq]

theorem _root_.RePPL.Inference.Exact.Enumerate.Equality.eval (equality : Equality ty)
    {left right : Val context ty} (leftPure : Syntax.Core.Pure left)
    (rightPure : Syntax.Core.Pure right) (input : Env base context) :
    (equality.same left right).eval base (equality.pure leftPure rightPure) input =
      semanticSame (left.eval base leftPure input) (right.eval base rightPure input) := by
  apply Bool.eq_iff_iff.mpr
  exact (equality.sound leftPure rightPure input).trans (semanticSame_iff _ _).symm

theorem gather_keys (same : ty.denote base → ty.denote base → Bool) (point : ty.denote base)
    (weight : NNReal) (rows : List (ty.denote base × NNReal)) :
    (gather same point weight rows).2.map Prod.fst =
      (rows.map Prod.fst).filter (fun other => !(same point other)) := by
  induction rows with
  | nil => rfl
  | cons row rest previous =>
      simp only [gather]
      split <;> simp_all

theorem compact_keys_nodup (rows : List (ty.denote base × NNReal)) :
    ((compact semanticSame rows).map Prod.fst).Nodup := by
  classical
  induction rows with
  | nil => exact List.nodup_nil
  | cons row rest previous =>
      change (row.1 :: (gather semanticSame row.1 row.2 (compact semanticSame rest)).2.map Prod.fst).Nodup
      rw [gather_keys, List.nodup_cons]
      refine ⟨?_, previous.filter _⟩
      intro member
      have different := (List.mem_filter.mp member).2
      have same : semanticSame row.1 row.1 = true := (semanticSame_iff _ _).mpr rfl
      rw [same] at different
      cases different

theorem compact_keys_subset (rows : List (ty.denote base × NNReal)) :
    (compact semanticSame rows).map Prod.fst ⊆ rows.map Prod.fst := by
  induction rows with
  | nil => exact List.Subset.refl _
  | cons row rest previous =>
      intro point member
      change point ∈ row.1 :: (gather semanticSame row.1 row.2 (compact semanticSame rest)).2.map Prod.fst at member
      rw [gather_keys] at member
      rcases List.mem_cons.mp member with same | later
      · exact List.mem_cons.mpr (Or.inl same)
      · exact List.mem_cons.mpr (Or.inr (previous (List.mem_filter.mp later).1))

@[trust_claim] theorem compact_length_le (rows : List (ty.denote base × NNReal))
    (support : List (ty.denote base)) (covered : ∀ row ∈ rows, row.1 ∈ support) :
    (compact semanticSame rows).length ≤ support.length := by
  have bounded := (compact_keys_nodup rows).length_le_of_subset (l₂ := support) ?_
  · simpa only [List.length_map] using bounded
  · intro point member
    obtain ⟨row, rowMember, same⟩ := List.mem_map.mp (compact_keys_subset rows member)
    exact same ▸ covered row rowMember

theorem gatherCode_eval (equality : Equality ty) (total : ty.total = true)
    {point : Val context (.product ty (.real .nonneg))}
    {rows : Val context (RuntimeTable.Entries ty)} (pointPure : Syntax.Core.Pure point)
    (rowsPure : Syntax.Core.Pure rows) (input : Env base context) :
    (gatherCode equality point rows).eval base (gatherCode_pure equality total pointPure rowsPure)
        input =
      let held := gather semanticSame (point.eval base pointPure input).1
        (point.eval base pointPure input).2
        (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsPure input))
      (held.1, Surface.Derived.ListLaw.denoteEncode base (.product ty (.real .nonneg)) held.2) := by
  unfold gatherCode
  refine (Surface.Derived.ListLaw.eval_listFold base _ input).trans ?_
  simp only [phrase_eval, Ty.share]
  induction Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsPure input) with
  | nil => simp only [gather, phrase_eval, Surface.Derived.ListLaw.eval_nilValue, List.foldr_nil]
  | cons row rest previous =>
      rw [List.foldr_cons, previous]
      rw [equality.eval
          (by
            simpa [Syntax.Core.Pure, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename,
              total_reads, total] using pointPure)
          (by simp [Syntax.Core.Pure, Phrase.admitted, total_reads, total])]
      simp only [phrase_eval, Var.get, Universe.eval_weaken, BinaryOp.eval,
        Surface.Derived.ListLaw.eval_consValue, Surface.Derived.ListLaw.denoteDecode_encode]
      simp only [gather]
      split <;> rename_i same <;> simp only [same, Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem insertCode_eval (equality : Equality ty) (total : ty.total = true)
    {row : Val context (.product ty (.real .nonneg))} {rows : Val context (RuntimeTable.Entries ty)}
    (rowPure : Syntax.Core.Pure row) (rowsPure : Syntax.Core.Pure rows) (input : Env base context) :
    (insertCode equality row rows).eval base (insertCode_pure equality total rowPure rowsPure)
        input =
      Surface.Derived.ListLaw.denoteEncode base (.product ty (.real .nonneg))
        (insert semanticSame (row.eval base rowPure input)
          (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsPure input))) := by
  unfold insertCode
  simp only [phrase_eval, Ty.share]
  have read := gatherCode_eval equality total
    (point := (.var .head : Val (.product ty (.real .nonneg) :: context)
      (.product ty (.real .nonneg))))
    (rows := rows.weaken (.product ty (.real .nonneg)))
    (by simp [Syntax.Core.Pure, Phrase.admitted, total_reads, total])
    ((Phrase.admitted_rename _ _).trans rowsPure) (row.eval base rowPure input, input)
  rw [read]
  simp only [phrase_eval, Var.get, Universe.eval_weaken, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.denoteDecode_encode]
  rfl

def compactCode (equality : Equality ty) (rows : Val context (RuntimeTable.Entries ty)) :
    Val context (RuntimeTable.Entries ty) :=
  let step := insertCode equality
    (ch% row, rest ⊢ row : Val (RuntimeTable.Entries ty :: .product ty (.real .nonneg) :: context)
      (.product ty (.real .nonneg)))
    (ch% row, rest ⊢ rest : Val (RuntimeTable.Entries ty :: .product ty (.real .nonneg) :: context)
      (RuntimeTable.Entries ty))
  ch% foldr (fun row rest => step) [] rows

theorem compactCode_pure (equality : Equality ty) (total : ty.total = true)
    {rows : Val context (RuntimeTable.Entries ty)} (pure : Syntax.Core.Pure rows) :
    Syntax.Core.Pure (compactCode equality rows) := by
  apply Surface.Derived.List.foldValue_pure
  · have body :=
      insertCode_pure equality total
        (row := (ch% row, rest ⊢ row : Val
          (RuntimeTable.Entries ty :: .product ty (.real .nonneg) :: context)
          (.product ty (.real .nonneg))))
        (rows := (ch% row, rest ⊢ rest : Val
          (RuntimeTable.Entries ty :: .product ty (.real .nonneg) :: context)
          (RuntimeTable.Entries ty)))
        (by simp [Syntax.Core.Pure, Phrase.admitted, total_reads, total])
        (by simp [Syntax.Core.Pure, Phrase.admitted, total_reads, total])
    simpa only [Syntax.Core.Pure, Phrase.admitted, total_reads, total, Bool.true_and] using body
  · exact Surface.Derived.List.nilValue_pure (by simp [total_reads, total])
  · exact pure

theorem compactCode_eval (equality : Equality ty) (total : ty.total = true)
    {rows : Val context (RuntimeTable.Entries ty)} (pure : Syntax.Core.Pure rows)
    (input : Env base context) :
    (compactCode equality rows).eval base (compactCode_pure equality total pure) input =
      Surface.Derived.ListLaw.denoteEncode base (.product ty (.real .nonneg))
        (compact semanticSame
          (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base pure input))) := by
  unfold compactCode
  refine (Surface.Derived.ListLaw.eval_listFold base _ input).trans ?_
  simp only [phrase_eval, Ty.share]
  induction Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base pure input) with
  | nil => exact Surface.Derived.ListLaw.eval_nilValue base _ input
  | cons row rest previous =>
      rw [List.foldr_cons, previous]
      rw [insertCode_eval equality total
          (by simp [Syntax.Core.Pure, Phrase.admitted, total_reads, total])
          (by simp [Syntax.Core.Pure, Phrase.admitted, total_reads, total])]
      simp only [phrase_eval, Var.get, Surface.Derived.ListLaw.denoteDecode_encode]
      rfl

def keyEquality (keyType : Syntax.Core.Key ty) : Equality ty where
  same := fun left right => Syntax.KeyCompare.keyEq keyType left right
  pure := fun leftPure rightPure => Meaning.Memo.Keys.keyEq_pure keyType leftPure rightPure
  sound := fun {_ left right} leftPure rightPure input =>
    Meaning.Memo.Keys.keyEq_eval keyType left right leftPure rightPure _ input

/-- The compaction of a table under an equality as a closed function. -/
def compactFunction (equality : Equality ty) :
    Val [] (.arrow (RuntimeTable.Entries ty) (RuntimeTable.Entries ty)) :=
  ch% fun rows => compactCode equality rows

theorem compactFunction_pure (equality : Equality ty) (total : ty.total = true) :
    Syntax.Core.Pure (compactFunction equality) := by
  have body := compactCode_pure equality total
    (rows := (.var .head : Val [RuntimeTable.Entries ty] (RuntimeTable.Entries ty)))
    (by simp [Syntax.Core.Pure, Phrase.admitted, total_reads, total])
  simp only [Syntax.Core.Pure] at body ⊢
  simpa only [compactFunction, Phrase.admitted, total_reads, total, Bool.true_and, Bool.and_true]
    using body

/-- The compaction of the rows: the closed function, marked as one to name, at
the rows. A program that compacts at several places writes the function at
each, and its emission names the function once where it is shared. -/
def compactApplied (equality : Equality ty) (rows : Val context (RuntimeTable.Entries ty)) :
    Val context (RuntimeTable.Entries ty) :=
  .app (Syntax.Binding.Share.marked
    (Syntax.Binding.Share.Closed.phrase ⟨_, compactFunction equality⟩)) rows

theorem compactApplied_pure (equality : Equality ty) (total : ty.total = true)
    {rows : Val context (RuntimeTable.Entries ty)} (pure : Syntax.Core.Pure rows) :
    Syntax.Core.Pure (compactApplied equality rows) := by
  have held : Syntax.Core.Pure (Syntax.Binding.Share.Closed.phrase (context := context)
      ⟨_, compactFunction equality⟩) :=
    (Phrase.admitted_rename _ _).trans (compactFunction_pure equality total)
  simp only [Syntax.Core.Pure] at pure held ⊢
  simp [compactApplied, Syntax.Binding.Share.marked, Phrase.admitted, total_reads, total, pure,
    held]

theorem compactApplied_eval (equality : Equality ty) (total : ty.total = true)
    {rows : Val context (RuntimeTable.Entries ty)} (pure : Syntax.Core.Pure rows)
    (input : Env base context) :
    (compactApplied equality rows).eval base (compactApplied_pure equality total pure) input =
      Surface.Derived.ListLaw.denoteEncode base (.product ty (.real .nonneg))
        (compact semanticSame
          (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base pure input))) := by
  have held : Syntax.Core.Pure (Syntax.Binding.Share.Closed.phrase (context := context)
      ⟨_, compactFunction equality⟩) :=
    (Phrase.admitted_rename _ _).trans (compactFunction_pure equality total)
  have read : (Syntax.Binding.Share.Closed.phrase (context := context)
        ⟨_, compactFunction equality⟩).eval base held input =
      (compactFunction equality).eval base (compactFunction_pure equality total)
        (Syntax.Binding.Renaming.eval base (fun boundVar => nomatch boundVar) input) :=
    congrFun (Phrase.eval_rename base _ _ held) input
  unfold compactApplied
  simp only [Syntax.Binding.Share.marked, phrase_eval, Var.get]
  refine (congrFun read (rows.eval base pure input)).trans ?_
  simp only [compactFunction, phrase_eval]
  exact (compactCode_eval equality total
      (rows := (.var .head : Val [RuntimeTable.Entries ty] (RuntimeTable.Entries ty)))
      (by simp [Syntax.Core.Pure, Phrase.admitted, total_reads, total])
      (rows.eval base pure input,
        Syntax.Binding.Renaming.eval base (fun boundVar => nomatch boundVar) input)).trans
    (by simp only [phrase_eval, Var.get])

def tidyCode (rows : Val context (RuntimeTable.Entries ty)) :
    Val context (RuntimeTable.Entries ty) :=
  match Syntax.Core.Key.infer ty with
  | some keyType =>
      match Sort.keyOrder? keyType with
      | some order => Sort.sortCompactApplied order rows
      | none => compactApplied (keyEquality keyType) rows
  | none => rows

theorem tidyCode_pure (total : ty.total = true) {rows : Val context (RuntimeTable.Entries ty)}
    (pure : Syntax.Core.Pure rows) : Syntax.Core.Pure (tidyCode rows) := by
  unfold tidyCode
  split
  · split
    · exact Sort.sortCompactApplied_pure _ total pure
    · exact compactApplied_pure _ total pure
  · exact pure

theorem tidyCode_law :
    ∃ tidied : (RuntimeTable.Entries ty).denote base → (RuntimeTable.Entries ty).denote base,
      (∀ (space : Space (ty.denote base)) (rows : (RuntimeTable.Entries ty).denote base),
        RuntimeTable.measure space (ListOps.listRead (tidied rows)) =
          RuntimeTable.measure space (ListOps.listRead rows)) ∧
      ∀ {context : Ctx} {rows : Val context (RuntimeTable.Entries ty)} (total : ty.total = true)
        (pure : Syntax.Core.Pure rows) (input : Env base context),
        (tidyCode rows).eval base (tidyCode_pure total pure) input =
          tidied (rows.eval base pure input) := by
  cases inferred : Syntax.Core.Key.infer ty with
  | none =>
      refine ⟨id, fun _ _ => rfl, fun {context rows} total pure input => ?_⟩
      exact RePPL.Distributions.Normal.LogDensity.eval_congr (by simp only [tidyCode, inferred]) _ pure input
  | some keyType =>
      cases ordered : Sort.keyOrder? keyType with
      | some order =>
          refine ⟨fun rows => Surface.Derived.ListLaw.denoteEncode base (.product ty (.real .nonneg))
              (Sort.sortCompact order.rel (Surface.Derived.ListLaw.denoteDecode base _ rows)),
            fun space rows => ?_, fun {context rows} total pure input => ?_⟩
          · refine (congrArg (RuntimeTable.measure space)
                ((ListOps.listRead_eq _).trans
                  (Surface.Derived.ListLaw.denoteDecode_encode base _ _))).trans ?_
            exact (Sort.measure_sortCompact order.rel space order.total _).trans
                (congrArg (RuntimeTable.measure space) (ListOps.listRead_eq rows).symm)
          · exact (RePPL.Distributions.Normal.LogDensity.eval_congr (by simp only [tidyCode, inferred, ordered]) _
                (Sort.sortCompactApplied_pure order total pure) input).trans
              (Sort.sortCompactApplied_eval order total pure input)
      | none =>
          refine ⟨fun rows => Surface.Derived.ListLaw.denoteEncode base (.product ty (.real .nonneg))
              (compact semanticSame (Surface.Derived.ListLaw.denoteDecode base _ rows)),
            fun space rows => ?_, fun {context rows} total pure input => ?_⟩
          · refine (congrArg (RuntimeTable.measure space)
                ((ListOps.listRead_eq _).trans
                  (Surface.Derived.ListLaw.denoteDecode_encode base _ _))).trans ?_
            exact (measure_compact space semanticSame
              (fun left right => (semanticSame_iff left right).mp) _).trans
                (congrArg (RuntimeTable.measure space) (ListOps.listRead_eq rows).symm)
          · exact (RePPL.Distributions.Normal.LogDensity.eval_congr (by simp only [tidyCode, inferred, ordered]) _
                (compactApplied_pure (keyEquality keyType) total pure) input).trans
              (compactApplied_eval (keyEquality keyType) total pure input)

end RePPL.Inference.Exact.Enumerate.Compact
