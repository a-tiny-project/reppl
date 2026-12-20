module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Exact.Enumerate.Compact.Emission

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Enumerate.Invariant

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type.Domain Ch.Syntax.Type

variable {α β : Type}

def Holds (point : α → Prop) (weight : β → Prop) (rows : List (α × β)) : Prop :=
  ∀ row ∈ rows, point row.1 ∧ weight row.2

theorem holds_nil (point : α → Prop) (weight : β → Prop) : Holds point weight [] :=
  fun _ member => False.elim (List.not_mem_nil member)

theorem holds_cons {point : α → Prop} {weight : β → Prop} {row : α × β} {rows : List (α × β)}
    (head : point row.1 ∧ weight row.2) (tail : Holds point weight rows) :
    Holds point weight (row :: rows) := by
  intro current member
  rcases List.mem_cons.mp member with same | later
  · exact same ▸ head
  · exact tail current later

variable (interpretation : Base) {context : Ctx} {ty : Ty}

theorem eval_congr {code other : Val context ty} (same : code = other)
    (pure : Syntax.Core.Pure code) (otherPure : Syntax.Core.Pure other)
    (input : Env interpretation context) :
    code.eval interpretation pure input = other.eval interpretation otherPure input := by
  cases same
  rfl

abbrev Read (rows : (RuntimeTable.Entries ty).denote interpretation) :=
  Surface.Derived.ListLaw.denoteDecode interpretation (.product ty (.real .nonneg)) rows

abbrev Product (left right : interpretation.Refined .nonneg) : interpretation.Refined .nonneg :=
  ⟨interpretation.mul left.val right.val, interpretation.mul_mem rfl left.property right.property⟩

abbrev Sum (left right : interpretation.Refined .nonneg) : interpretation.Refined .nonneg :=
  ⟨interpretation.add left.val right.val, interpretation.add_mem rfl left.property right.property⟩

abbrev One : interpretation.Refined .nonneg :=
  LiteralForm.denote interpretation (place := .top) (.real .nonneg) (⟨1, rfl⟩ : RatIn .nonneg)

def Preserves (inputs : Env interpretation context → Prop) (point : ty.denote interpretation → Prop)
    (weight : interpretation.Refined .nonneg → Prop)
    (code : Val context (Walk.Accum ListOps.listCarrier ty)) (pure : Syntax.Core.Pure code) :
    Prop :=
  ∀ input,
    inputs input →
      ∀ factor,
        weight factor →
          ∀ rest,
            Holds point weight (Read interpretation rest) →
              Holds point weight
                (Read interpretation (code.eval interpretation pure input factor rest))

theorem nil_eval
    (pure : Syntax.Core.Pure (ListOps.listCarrier.nil : Val context (RuntimeTable.Entries ty)))
    (input : Env interpretation context) :
    (ListOps.listCarrier.nil : Val context (RuntimeTable.Entries ty)).eval interpretation pure
        input =
      Surface.Derived.ListLaw.denoteEncode interpretation (.product ty (.real .nonneg)) [] :=
  Surface.Derived.ListLaw.eval_nilValue interpretation pure input

theorem start_eval {code : Val context (Walk.Accum ListOps.listCarrier ty)}
    (total : ty.total = true) (pure : Syntax.Core.Pure code) (input : Env interpretation context) :
    (Walk.startCode ListOps.listCarrier code).eval interpretation
        (Walk.startCode_pure ListOps.listCarrier total pure) input =
      code.eval interpretation pure input (One interpretation)
        (Surface.Derived.ListLaw.denoteEncode interpretation (.product ty (.real .nonneg)) []) := by
  simp only [Walk.startCode, phrase_eval, ListOps.listCarrier,
    Surface.Derived.ListLaw.eval_nilValue]

theorem start {inputs : Env interpretation context → Prop} {point : ty.denote interpretation → Prop}
    {weight : interpretation.Refined .nonneg → Prop}
    {code : Val context (Walk.Accum ListOps.listCarrier ty)} (total : ty.total = true)
    (pure : Syntax.Core.Pure code)
    (preserves : Preserves interpretation inputs point weight code pure)
    (one : weight (One interpretation)) (input : Env interpretation context)
    (valid : inputs input) :
    Holds point weight
      (Read interpretation
        ((Walk.startCode ListOps.listCarrier code).eval interpretation
          (Walk.startCode_pure ListOps.listCarrier total pure) input)) := by
  have empty : Holds point weight
      (Read interpretation
        (Surface.Derived.ListLaw.denoteEncode interpretation (.product ty (.real .nonneg))
          [])) := by
    simp only [Read, Surface.Derived.ListLaw.denoteDecode_encode]
    exact holds_nil point weight
  simpa only [Walk.startCode, phrase_eval, ListOps.listCarrier,
    Surface.Derived.ListLaw.eval_nilValue] using preserves input valid (One interpretation) one _
    empty

theorem bind_eval {first : Ty} (firstTotal : first.total = true) (total : ty.total = true)
    {next : Val (first :: context) (Walk.Accum ListOps.listCarrier ty)}
    {source : Val context (Walk.Accum ListOps.listCarrier first)} (nextPure : Syntax.Core.Pure next)
    (sourcePure : Syntax.Core.Pure source) (input : Env interpretation context)
    (factor : interpretation.Refined .nonneg)
    (rest : (RuntimeTable.Entries ty).denote interpretation) :
    (Walk.bindCode ListOps.listCarrier next source).eval interpretation
        (Walk.bindCode_pure ListOps.listCarrier firstTotal total nextPure sourcePure) input factor
        rest =
      (Read interpretation
          ((Walk.startCode ListOps.listCarrier source).eval interpretation
            (Walk.startCode_pure ListOps.listCarrier firstTotal sourcePure) input)).foldr
        (fun row sofar =>
          next.eval interpretation nextPure (row.1, input) (Product interpretation factor row.2)
            sofar)
        rest := by
  simp only [Walk.bindCode, phrase_eval, Ty.share]
  change (Val.listFold _ _ _).eval interpretation _ _ = _
  refine (Surface.Derived.ListLaw.eval_foldValue interpretation
      (by
        simp [Syntax.Core.Pure, Phrase.admitted, total_reads, firstTotal, total,
          ListOps.listCarrier])
      (by simp [Syntax.Core.Pure, Phrase.admitted, total_reads, total, ListOps.listCarrier])
      (Walk.startCode_pure ListOps.listCarrier firstTotal
        (by simp [Syntax.Core.Pure, Phrase.admitted, total_reads, firstTotal, ListOps.listCarrier]))
      _).trans
    ?_
  simp only [Walk.startCode, phrase_eval, Var.get, BinaryOp.eval, Ty.share, nil_eval]

theorem bind {first : Ty} {inputs : Env interpretation context → Prop}
    {sourcePoint : first.denote interpretation → Prop} {point : ty.denote interpretation → Prop}
    {weight : interpretation.Refined .nonneg → Prop}
    {next : Val (first :: context) (Walk.Accum ListOps.listCarrier ty)}
    {source : Val context (Walk.Accum ListOps.listCarrier first)} (firstTotal : first.total = true)
    (total : ty.total = true) (nextPure : Syntax.Core.Pure next)
    (sourcePure : Syntax.Core.Pure source)
    (sourceHolds : Preserves interpretation inputs sourcePoint weight source sourcePure)
    (nextHolds : Preserves interpretation
      (fun (input : Env interpretation (first :: context)) => sourcePoint input.1 ∧ inputs input.2)
      point weight next nextPure)
    (one : weight (One interpretation))
    (multiply : ∀ left right,
      weight left → weight right → weight (Product interpretation left right)) :
    Preserves interpretation inputs point weight (Walk.bindCode ListOps.listCarrier next source)
      (Walk.bindCode_pure ListOps.listCarrier firstTotal total nextPure sourcePure) := by
  intro input valid factor factorValid rest restValid
  rw [bind_eval interpretation firstTotal total nextPure sourcePure]
  have sourceRows := start interpretation firstTotal sourcePure sourceHolds one input valid
  generalize Read interpretation ((Walk.startCode ListOps.listCarrier source).eval interpretation
    (Walk.startCode_pure ListOps.listCarrier firstTotal sourcePure) input) = rows at sourceRows ⊢
  induction rows with
  | nil => exact restValid
  | cons row rows previous =>
      have head := sourceRows row List.mem_cons_self
      have tail : Holds sourcePoint weight rows := fun current member =>
        sourceRows current (List.mem_cons_of_mem _ member)
      exact nextHolds (row.1, input) ⟨head.1, valid⟩ _ (multiply factor row.2 factorValid head.2) _
        (previous tail)

theorem ret {inputs : Env interpretation context → Prop} {point : ty.denote interpretation → Prop}
    {weight : interpretation.Refined .nonneg → Prop} {value : Val context ty}
    (total : ty.total = true) (pure : Syntax.Core.Pure value)
    (values : ∀ input, inputs input → point (value.eval interpretation pure input)) :
    Preserves interpretation inputs point weight (Walk.retCode ListOps.listCarrier value)
      (Walk.emits_ret ListOps.listCarrier total pure).pure := by
  intro input valid factor factorValid rest restValid
  simp only [Walk.retCode, phrase_eval, ListOps.listCarrier, Ty.share]
  rw [Surface.Derived.ListLaw.eval_consValue interpretation]
  simp only [Read, Surface.Derived.ListLaw.denoteDecode_encode]
  simp only [phrase_eval, Var.get]
  exact holds_cons ⟨values input valid, factorValid⟩ restValid

theorem scoreBind {inputs : Env interpretation context → Prop}
    {point : ty.denote interpretation → Prop} {weight : interpretation.Refined .nonneg → Prop}
    {next : Val (.unit :: context) (Walk.Accum ListOps.listCarrier ty)}
    {score : Val context (.real .nonneg)} (nextPure : Syntax.Core.Pure next)
    (scorePure : Syntax.Core.Pure score)
    (pure : Syntax.Core.Pure (Walk.scoreBindCode ListOps.listCarrier next score))
    (nextHolds : Preserves interpretation
      (fun (input : Env interpretation (.unit :: context)) => inputs input.2) point weight next
      nextPure)
    (scores : ∀ input, inputs input → weight (score.eval interpretation scorePure input))
    (multiply : ∀ left right,
      weight left → weight right → weight (Product interpretation left right)) :
    Preserves interpretation inputs point weight (Walk.scoreBindCode ListOps.listCarrier next score)
      pure := by
  intro input valid factor factorValid rest restValid
  simpa only [Walk.scoreBindCode, phrase_eval, Ty.share, Var.get, BinaryOp.eval] using nextHolds
    ((), input) valid _ (multiply _ _ factorValid (scores input valid)) rest restValid

def gather (add : β → β → β) (same : α → α → Bool) (point : α) (weight : β) :
    List (α × β) → β × List (α × β)
  | [] => (weight, [])
  | row :: rest =>
      let tail := gather add same point weight rest
      if same point row.1 then (add row.2 tail.1, tail.2) else (tail.1, row :: tail.2)

def insert (add : β → β → β) (same : α → α → Bool) (row : α × β) (rows : List (α × β)) :
    List (α × β) :=
  let held := gather add same row.1 row.2 rows
  (row.1, held.1) :: held.2

def compact (add : β → β → β) (same : α → α → Bool) (rows : List (α × β)) : List (α × β) :=
  rows.foldr (insert add same) []

theorem gather_holds {point : α → Prop} {weight : β → Prop} (add : β → β → β)
    (closed : ∀ left right, weight left → weight right → weight (add left right))
    (same : α → α → Bool) (value : α) (factor : β) (factorValid : weight factor)
    (rows : List (α × β)) (valid : Holds point weight rows) :
    weight (gather add same value factor rows).1 ∧
      Holds point weight (gather add same value factor rows).2 := by
  induction rows with
  | nil => exact ⟨factorValid, holds_nil point weight⟩
  | cons row rest previous =>
      have head := valid row List.mem_cons_self
      have tail := previous (fun current member => valid current (List.mem_cons_of_mem _ member))
      simp only [gather]
      split
      · exact ⟨closed row.2 _ head.2 tail.1, tail.2⟩
      · exact ⟨tail.1, holds_cons head tail.2⟩

theorem compact_holds {point : α → Prop} {weight : β → Prop} (add : β → β → β)
    (closed : ∀ left right, weight left → weight right → weight (add left right))
    (same : α → α → Bool) (rows : List (α × β)) (valid : Holds point weight rows) :
    Holds point weight (compact add same rows) := by
  induction rows with
  | nil => exact holds_nil point weight
  | cons row rest previous =>
      have head := valid row List.mem_cons_self
      have tail := previous (fun current member => valid current (List.mem_cons_of_mem _ member))
      have held := gather_holds add closed same row.1 row.2 head.2 _ tail
      exact holds_cons ⟨head.1, held.1⟩ held.2

structure EqualityAt (equality : Equality ty) where
  same : ty.denote interpretation → ty.denote interpretation → Bool
  eval : ∀ {context : Ctx} {left right : Val context ty}
    (leftPure : Syntax.Core.Pure left) (rightPure : Syntax.Core.Pure right) (input : Env interpretation context),
    (equality.same left right).eval interpretation (equality.pure leftPure rightPure) input =
      same (left.eval interpretation leftPure input) (right.eval interpretation rightPure input)

def realEquality : EqualityAt interpretation Equality.real where
  same left right :=
    if interpretation.lt left.val right.val then false
    else if interpretation.lt right.val left.val then false
    else true
  eval {context} {left} {right} leftPure rightPure input := by
    simp only [Equality.real, phrase_eval, BinaryOp.eval, LiteralForm.denote]
    cases forward : interpretation.lt (left.eval interpretation leftPure input).val
      (right.eval interpretation rightPure input).val <;>
      cases backward : interpretation.lt (right.eval interpretation rightPure input).val
        (left.eval interpretation leftPure input).val <;>
      simp only [Bool.false_eq_true, ↓reduceIte]

theorem gather_eval (equality : Equality ty) (atBase : EqualityAt interpretation equality)
    (total : ty.total = true) {point : Val context (.product ty (.real .nonneg))}
    {rows : Val context (RuntimeTable.Entries ty)} (pointPure : Syntax.Core.Pure point)
    (rowsPure : Syntax.Core.Pure rows) (input : Env interpretation context) :
    (Compact.gatherCode equality point rows).eval interpretation
        (Compact.gatherCode_pure equality total pointPure rowsPure) input =
      let held := gather (Sum interpretation) atBase.same
        (point.eval interpretation pointPure input).1 (point.eval interpretation pointPure input).2
        (Read interpretation (rows.eval interpretation rowsPure input))
      (held.1,
        Surface.Derived.ListLaw.denoteEncode interpretation (.product ty (.real .nonneg))
          held.2) := by
  have consAdmitted {ctx : Ctx} {element : Ty} (head : Val ctx element) (tail : Val ctx
    (.list element)) : (Val.listCons head tail).admitted = (head.admitted && tail.admitted) :=
    Bool.eq_iff_iff.mpr
      ((Surface.Derived.List.consValue_pure_iff head tail).trans Bool.and_eq_true_iff.symm)
  unfold Compact.gatherCode
  refine (Surface.Derived.ListLaw.eval_foldValue interpretation (by
        simp [Syntax.Core.Pure, Phrase.admitted, total_reads, total, consAdmitted,
          equality.pure (left := Val.fst ((point.weaken (.product ty (.real .nonneg))).weaken (Compact.Gathered ty)))
            (right := (ch% current, held ⊢ current.1 : Val (Compact.Gathered ty :: .product ty (.real .nonneg) :: context) ty))
            (by simpa [Syntax.Core.Pure, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename, total_reads, total] using pointPure)
            (by simp [Syntax.Core.Pure, Phrase.admitted, total_reads, total])])
      (by
        simpa [Syntax.Core.Pure, Phrase.admitted, Surface.Derived.List.nilValue_pure, total_reads,
          total] using pointPure)
      rowsPure input).trans ?_
  simp only [phrase_eval, Ty.share]
  simp only [Read]
  induction Surface.Derived.ListLaw.denoteDecode interpretation (.product ty (.real .nonneg)) (rows.eval interpretation rowsPure input) with
  | nil => simp only [gather, phrase_eval, Surface.Derived.ListLaw.eval_nilValue, List.foldr_nil]
  | cons row rest previous =>
      rw [List.foldr_cons, previous]
      rw [atBase.eval
          (by
            simpa [Syntax.Core.Pure, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename,
              total_reads, total] using pointPure)
          (by simp [Syntax.Core.Pure, Phrase.admitted, total_reads, total])]
      simp only [phrase_eval, Var.get, Phrase.weaken, Phrase.eval_rename, JDen.comap,
        Renaming.eval_weaken, BinaryOp.eval, Surface.Derived.ListLaw.eval_consValue,
        Surface.Derived.ListLaw.denoteDecode_encode]
      simp only [gather]
      split <;> rename_i same <;> simp only [same, Bool.false_eq_true, ↓reduceIte]

theorem insert_eval (equality : Equality ty) (atBase : EqualityAt interpretation equality)
    (total : ty.total = true) {row : Val context (.product ty (.real .nonneg))}
    {rows : Val context (RuntimeTable.Entries ty)} (rowPure : Syntax.Core.Pure row)
    (rowsPure : Syntax.Core.Pure rows) (input : Env interpretation context) :
    (Compact.insertCode equality row rows).eval interpretation
        (Compact.insertCode_pure equality total rowPure rowsPure) input =
      Surface.Derived.ListLaw.denoteEncode interpretation (.product ty (.real .nonneg))
        (insert (Sum interpretation) atBase.same (row.eval interpretation rowPure input)
          (Read interpretation (rows.eval interpretation rowsPure input))) := by
  unfold Compact.insertCode
  simp only [phrase_eval, Ty.share]
  have read := gather_eval interpretation equality atBase total
    (point := (.var .head : Val (.product ty (.real .nonneg) :: context)
      (.product ty (.real .nonneg))))
    (rows := rows.weaken (.product ty (.real .nonneg)))
    (by simp [Syntax.Core.Pure, Phrase.admitted, total_reads, total])
    ((Phrase.admitted_rename _ _).trans rowsPure) (row.eval interpretation rowPure input, input)
  rw [read]
  simp only [phrase_eval, Var.get, Phrase.weaken, Phrase.eval_rename, JDen.comap,
    Renaming.eval_weaken, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.denoteDecode_encode]
  rfl

theorem compact_eval (equality : Equality ty) (atBase : EqualityAt interpretation equality)
    (total : ty.total = true) {rows : Val context (RuntimeTable.Entries ty)}
    (pure : Syntax.Core.Pure rows) (input : Env interpretation context) :
    (Compact.compactCode equality rows).eval interpretation
        (Compact.compactCode_pure equality total pure) input =
      Surface.Derived.ListLaw.denoteEncode interpretation (.product ty (.real .nonneg))
        (compact (Sum interpretation) atBase.same
          (Read interpretation (rows.eval interpretation pure input))) := by
  have body :=
    Compact.insertCode_pure equality total
      (row := (ch% row, rest ⊢ row : Val
        (RuntimeTable.Entries ty :: .product ty (.real .nonneg) :: context)
        (.product ty (.real .nonneg))))
      (rows := (ch% row, rest ⊢ rest : Val
        (RuntimeTable.Entries ty :: .product ty (.real .nonneg) :: context)
        (RuntimeTable.Entries ty)))
      (by simp [Syntax.Core.Pure, Phrase.admitted, total_reads, total])
      (by simp [Syntax.Core.Pure, Phrase.admitted, total_reads, total])
  unfold Compact.compactCode
  refine (Surface.Derived.ListLaw.eval_foldValue interpretation
      (by
        simpa only [Syntax.Core.Pure, Phrase.admitted, total_reads, total,
          Bool.true_and] using body)
      (Surface.Derived.List.nilValue_pure (by simp [total_reads, total])) pure input).trans
    ?_
  simp only [phrase_eval, Ty.share, Read]
  induction Surface.Derived.ListLaw.denoteDecode interpretation (.product ty (.real .nonneg)) (rows.eval interpretation pure input) with
  | nil => exact Surface.Derived.ListLaw.eval_nilValue interpretation _ input
  | cons row rest previous =>
      rw [List.foldr_cons, previous]
      rw [insert_eval interpretation equality atBase total
          (by simp [Syntax.Core.Pure, Phrase.admitted, total_reads, total])
          (by simp [Syntax.Core.Pure, Phrase.admitted, total_reads, total])]
      simp only [phrase_eval, Var.get, Read, Surface.Derived.ListLaw.denoteDecode_encode]
      rfl

theorem compactEmission_eval (equality : Equality ty) (atBase : EqualityAt interpretation equality)
    (total : ty.total = true) {code : Val context (Walk.Accum ListOps.listCarrier ty)}
    (pure : Syntax.Core.Pure code) (input : Env interpretation context)
    (factor : interpretation.Refined .nonneg)
    (rows : (RuntimeTable.Entries ty).denote interpretation) :
    (Compact.compactEmission equality code).eval interpretation
        (Compact.compactEmission_pure equality total pure) input factor rows =
      Surface.Derived.ListLaw.denoteEncode interpretation (.product ty (.real .nonneg))
        (compact (Sum interpretation) atBase.same
          (Read interpretation (code.eval interpretation pure input factor rows))) := by
  unfold Compact.compactEmission
  simp only [phrase_eval, Ty.share]
  exact (compact_eval interpretation equality atBase total
      (rows := (ch% run, weight, rest ⊢ run weight rest : Val
        (RuntimeTable.Entries ty :: .real .nonneg :: Walk.Accum ListOps.listCarrier ty :: context)
        (RuntimeTable.Entries ty)))
      (by simp [Syntax.Core.Pure, Phrase.admitted, total_reads, total, ListOps.listCarrier])
      (rows, factor, code.eval interpretation pure input, input)).trans
    (by simp only [phrase_eval, Var.get])

theorem compaction (equality : Equality ty) (atBase : EqualityAt interpretation equality)
    (total : ty.total = true) {inputs : Env interpretation context → Prop}
    {point : ty.denote interpretation → Prop} {weight : interpretation.Refined .nonneg → Prop}
    {code : Val context (Walk.Accum ListOps.listCarrier ty)} (pure : Syntax.Core.Pure code)
    (preserves : Preserves interpretation inputs point weight code pure)
    (add : ∀ left right, weight left → weight right → weight (Sum interpretation left right)) :
    Preserves interpretation inputs point weight (Compact.compactEmission equality code)
      (Compact.compactEmission_pure equality total pure) := by
  intro input valid factor factorValid rest restValid
  rw [compactEmission_eval interpretation equality atBase total pure, Read,
    Surface.Derived.ListLaw.denoteDecode_encode]
  exact compact_holds (Sum interpretation) add atBase.same _
    (preserves input valid factor factorValid rest restValid)

theorem gather_keys (add : β → β → β) (same : α → α → Bool) (point : α) (weight : β)
    (rows : List (α × β)) :
    (gather add same point weight rows).2.map Prod.fst =
      (rows.map Prod.fst).filter (fun other => !(same point other)) := by
  induction rows with
  | nil => rfl
  | cons row rest previous =>
      simp only [gather]
      split <;> simp_all

theorem compact_keys_nodup (add : β → β → β) (same : α → α → Bool)
    (reflexive : ∀ value, same value value = true) (rows : List (α × β)) :
    ((compact add same rows).map Prod.fst).Nodup := by
  induction rows with
  | nil => exact List.nodup_nil
  | cons row rest previous =>
      change (row.1 :: (gather add same row.1 row.2 (compact add same rest)).2.map Prod.fst).Nodup
      rw [gather_keys, List.nodup_cons]
      refine ⟨?_, previous.filter _⟩
      intro member
      have different := (List.mem_filter.mp member).2
      rw [reflexive row.1] at different
      cases different

theorem compact_keys_subset (add : β → β → β) (same : α → α → Bool) (rows : List (α × β)) :
    (compact add same rows).map Prod.fst ⊆ rows.map Prod.fst := by
  induction rows with
  | nil => exact List.Subset.refl _
  | cons row rest previous =>
      intro point member
      change point ∈ row.1 :: (gather add same row.1 row.2 (compact add same rest)).2.map Prod.fst at member
      rw [gather_keys] at member
      rcases List.mem_cons.mp member with same | later
      · exact List.mem_cons.mpr (Or.inl same)
      · exact List.mem_cons.mpr (Or.inr (previous (List.mem_filter.mp later).1))

theorem compact_length_le (add : β → β → β) (same : α → α → Bool)
    (reflexive : ∀ value, same value value = true) (rows : List (α × β)) (support : List α)
    (covered : ∀ row ∈ rows, row.1 ∈ support) :
    (compact add same rows).length ≤ support.length := by
  have bounded :=
    (compact_keys_nodup add same reflexive rows).length_le_of_subset (l₂ := support) ?_
  · simpa only [List.length_map] using bounded
  · intro point member
    obtain ⟨row, member, same⟩ := List.mem_map.mp (compact_keys_subset add same rows member)
    exact same ▸ covered row member

theorem compaction_length (equality : Equality ty) (atBase : EqualityAt interpretation equality)
    (reflexive : ∀ point, atBase.same point point = true) (total : ty.total = true)
    {inputs : Env interpretation context → Prop} {weight : interpretation.Refined .nonneg → Prop}
    (support : List (ty.denote interpretation))
    {code : Val context (Walk.Accum ListOps.listCarrier ty)} (pure : Syntax.Core.Pure code)
    (preserves : Preserves interpretation inputs (· ∈ support) weight code pure)
    (one : weight (One interpretation)) (input : Env interpretation context)
    (valid : inputs input) :
    (Read interpretation
        ((Walk.startCode ListOps.listCarrier (Compact.compactEmission equality code)).eval
          interpretation
          (Walk.startCode_pure ListOps.listCarrier total
            (Compact.compactEmission_pure equality total pure))
          input)).length ≤ support.length := by
  rw [start_eval interpretation total (Compact.compactEmission_pure equality total pure),
    compactEmission_eval interpretation equality atBase total pure, Read,
    Surface.Derived.ListLaw.denoteDecode_encode]
  have rows := start interpretation total pure preserves one input valid
  rw [start_eval interpretation total pure] at rows
  exact compact_length_le (Sum interpretation) atBase.same reflexive _ support
    (fun row member => (rows row member).1)

end RePPL.Inference.Exact.Enumerate.Invariant
