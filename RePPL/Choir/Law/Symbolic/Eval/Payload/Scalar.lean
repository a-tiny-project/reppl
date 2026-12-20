module

public import RePPL.Choir.Law.Symbolic.Eval.Interface
public import RePPL.Choir.Law.Table.Scalar

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law.Symbolic.Eval.Payload.Scalar

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type Choir.Law Probability.QuasiBorel
open Probability.Real.Construction

theorem concreteUnary_agrees {sample : Probability.Measure.Real.Carrier} {operand result : Ty}
    (op : UnaryOp operand result) {value : Semantics.Symbolic.Value operand}
    {point : (Meaning.Space.Types.space operand).Carrier}
    (related : Agrees sample operand value point)
    {tree : Semantics.Draw.Decision (Semantics.Symbolic.Value result)}
    (ran : (do
        let concrete ← Semantics.Symbolic.Convert.reify operand value
        let answer ← Semantics.Value.storedUnary op concrete
        Semantics.Symbolic.Eval.pureOutcome (← Semantics.Symbolic.Convert.embed result answer)) =
      some tree) :
    Agrees sample result (tree.at sample) ((Meaning.Space.Operations.unaryValue op) point) := by
  obtain ⟨concrete, reified, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨answer, answered, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨symbolic, embedded, same⟩ := Option.bind_eq_some_iff.mp ran
  cases Option.some.inj same
  exact Convert.embed_agrees
    (Table.Scalar.storedUnary_agrees op (Convert.reify_agrees related reified) answered) embedded

theorem unary_agrees {sample : Probability.Measure.Real.Carrier} {operand result : Ty}
    (op : UnaryOp operand result) {value : Semantics.Symbolic.Value operand}
    {point : (Meaning.Space.Types.space operand).Carrier}
    (related : Agrees sample operand value point)
    {tree : Semantics.Draw.Decision (Semantics.Symbolic.Value result)}
    (ran : Semantics.Symbolic.Eval.unary op value = some tree) :
    Agrees sample result (tree.at sample) ((Meaning.Space.Operations.unaryValue op) point) := by
  cases op <;> try exact concreteUnary_agrees _ related ran
  case widen le =>
    cases value with
    | inl concrete =>
        simp only [Semantics.Symbolic.Eval.unary] at ran
        obtain ⟨answer, answered, same⟩ := Option.map_eq_some_iff.mp ran
        cases same
        exact Convert.embed_agrees
          (Table.Scalar.storedUnary_agrees (.widen le) (Convert.reify_agrees related rfl) answered) rfl
    | inr affine =>
        cases ran
        exact related
  case neg =>
    cases value with
    | inl concrete =>
        simp only [Semantics.Symbolic.Eval.unary] at ran
        obtain ⟨answer, answered, same⟩ := Option.map_eq_some_iff.mp ran
        cases same
        exact Convert.embed_agrees
          (Table.Scalar.storedUnary_agrees .neg (Convert.reify_agrees related rfl) answered) rfl
    | inr affine =>
        cases ran
        exact agrees_real_neg related rfl

theorem bool_eq_of_true_iff {left right : Bool} (same : left = true ↔ right = true) :
    left = right := by
  cases left <;> cases right <;> simp_all

theorem comparisonTree_at (cut : Semantics.Draw.Affine.Cut)
    (sample : Probability.Measure.Real.Carrier) :
    (match cut with
        | .constant value => Semantics.Draw.Decision.leaf value
        | cut => Semantics.Draw.Decision.branch cut (.leaf true) (.leaf false)).at sample =
      cut.holds sample := by
  cases cut with
  | constant value => rfl
  | below threshold =>
      change (if (Semantics.Draw.Affine.Cut.below threshold).holds sample then true else false) = _
      cases (Semantics.Draw.Affine.Cut.below threshold).holds sample <;> rfl
  | above threshold =>
      change (if (Semantics.Draw.Affine.Cut.above threshold).holds sample then true else false) = _
      cases (Semantics.Draw.Affine.Cut.above threshold).holds sample <;> rfl

theorem affineBinary_agrees {sample : Probability.Measure.Real.Carrier} {left right result : Ty}
    (op : BinaryOp left right result) {first : Semantics.Symbolic.Value left}
    {second : Semantics.Symbolic.Value right}
    {firstPoint : (Meaning.Space.Types.space left).Carrier}
    {secondPoint : (Meaning.Space.Types.space right).Carrier}
    (firstRelated : Agrees sample left first firstPoint)
    (secondRelated : Agrees sample right second secondPoint)
    {tree : Semantics.Draw.Decision (Semantics.Symbolic.Value result)}
    (ran : Semantics.Symbolic.Eval.affineBinary op first second = some tree) :
    Agrees sample result (tree.at sample)
      ((Meaning.Space.Operations.binaryValue op) (firstPoint, secondPoint)) := by
  cases op with
  | add row =>
      cases ran
      exact agrees_real_add firstRelated secondRelated rfl
  | sub =>
      cases ran
      exact agrees_real_sub firstRelated secondRelated rfl
  | mul row =>
      obtain ⟨answer, answered, same⟩ := Option.map_eq_some_iff.mp ran
      cases same
      exact agrees_real_mul firstRelated secondRelated answered rfl
  | div row =>
      obtain ⟨answer, answered, same⟩ := Option.map_eq_some_iff.mp ran
      cases same
      exact agrees_real_div firstRelated secondRelated answered rfl
  | lt domain =>
      classical
      obtain ⟨cut, compared, same⟩ := Option.map_eq_some_iff.mp ran
      cases same
      change (match cut with
        | .constant value => Semantics.Draw.Decision.leaf value
        | cut => Semantics.Draw.Decision.branch cut (.leaf true) (.leaf false)).at sample = _
      apply (comparisonTree_at cut sample).trans
      have comparison := agrees_real_compare firstRelated secondRelated compared
      have semantic : ((Meaning.Space.Operations.binaryValue (.lt domain)) (firstPoint, secondPoint)) = true ↔
          Dedekind.lt firstPoint.val secondPoint.val := by
        change @decide (Dedekind.lt firstPoint.val secondPoint.val) _ = true ↔ _
        exact decide_eq_true_iff
      exact bool_eq_of_true_iff (comparison.trans semantic.symm)
  | natEq => cases ran
  | natAdd => cases ran
  | natSub => cases ran
  | natMul => cases ran
  | natDiv => cases ran
  | natMod => cases ran
  | natLt => cases ran

theorem binary_agrees {sample : Probability.Measure.Real.Carrier} {left right result : Ty}
    (op : BinaryOp left right result) {first : Semantics.Symbolic.Value left}
    {second : Semantics.Symbolic.Value right}
    {firstPoint : (Meaning.Space.Types.space left).Carrier}
    {secondPoint : (Meaning.Space.Types.space right).Carrier}
    (firstRelated : Agrees sample left first firstPoint)
    (secondRelated : Agrees sample right second secondPoint)
    {tree : Semantics.Draw.Decision (Semantics.Symbolic.Value result)}
    (ran : Semantics.Symbolic.Eval.binary op first second = some tree) :
    Agrees sample result (tree.at sample)
      ((Meaning.Space.Operations.binaryValue op) (firstPoint, secondPoint)) := by
  unfold Semantics.Symbolic.Eval.binary at ran
  split at ran
  · rename_i a b firstReified secondReified
    obtain ⟨answer, answered, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨symbolic, embedded, same⟩ := Option.bind_eq_some_iff.mp ran
    cases Option.some.inj same
    exact Convert.embed_agrees
      (Table.Scalar.storedBinary_agrees op (Convert.reify_agrees firstRelated firstReified)
        (Convert.reify_agrees secondRelated secondReified) answered)
      embedded
  · exact affineBinary_agrees op firstRelated secondRelated ran

theorem unaryEntry_agrees {sample : Probability.Measure.Real.Carrier} {slots : Slots}
    {store : Semantics.Symbolic.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree sample slots store point) (mnemonic : Dialect.Mnemonic)
    (level : Nat) (result : Ty)
    {value : Hom (Meaning.Space.Types.environment (context slots))
      (Meaning.Space.Types.space result)}
    (lawful : Choir.Law.unaryLaw slots mnemonic level result = some value)
    {tree : Semantics.Draw.Decision Semantics.Symbolic.Value.Entry}
    (ran : Semantics.Symbolic.Eval.unaryEntry store mnemonic level result = some tree) :
    Store.EntryAgrees sample result (tree.at sample) (value point) := by
  unfold Choir.Law.unaryLaw at lawful
  obtain ⟨⟨operand, bound⟩, located, lawful⟩ := Option.bind_eq_some_iff.mp lawful
  obtain ⟨op, named, lawful⟩ := Option.bind_eq_some_iff.mp lawful
  obtain ⟨reader, found, rfl⟩ := Option.map_eq_some_iff.mp lawful
  unfold Semantics.Symbolic.Eval.unaryEntry at ran
  obtain ⟨raw, present, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨stored, rfl, related⟩ := agrees.readEntry found present
  change ((Dialect.Law.unaryOf mnemonic operand result).bind fun decoded =>
    (Semantics.Symbolic.Eval.unary decoded stored).bind fun answers => some (answers.map fun answer => ⟨result, answer⟩)) = some tree at ran
  rw [named, Option.bind_some] at ran
  obtain ⟨answers, answered, same⟩ := Option.bind_eq_some_iff.mp ran
  cases Option.some.inj same
  rw [Semantics.Draw.Decision.map_at]
  exact ⟨answers.at sample, rfl, unary_agrees op related answered⟩

theorem binaryEntry_agrees {sample : Probability.Measure.Real.Carrier} {slots : Slots}
    {store : Semantics.Symbolic.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree sample slots store point) (mnemonic : Dialect.Mnemonic)
    (left right : Nat) (result : Ty)
    {value : Hom (Meaning.Space.Types.environment (context slots))
      (Meaning.Space.Types.space result)}
    (lawful : Choir.Law.binaryLaw slots mnemonic left right result = some value)
    {tree : Semantics.Draw.Decision Semantics.Symbolic.Value.Entry}
    (ran : Semantics.Symbolic.Eval.binaryEntry store mnemonic left right result = some tree) :
    Store.EntryAgrees sample result (tree.at sample) (value point) := by
  unfold Choir.Law.binaryLaw at lawful
  obtain ⟨⟨firstTy, firstBound⟩, firstLocated, lawful⟩ := Option.bind_eq_some_iff.mp lawful
  obtain ⟨⟨secondTy, secondBound⟩, secondLocated, lawful⟩ := Option.bind_eq_some_iff.mp lawful
  obtain ⟨op, named, lawful⟩ := Option.bind_eq_some_iff.mp lawful
  obtain ⟨head, firstFound, lawful⟩ := Option.bind_eq_some_iff.mp lawful
  obtain ⟨tail, secondFound, rfl⟩ := Option.map_eq_some_iff.mp lawful
  unfold Semantics.Symbolic.Eval.binaryEntry at ran
  obtain ⟨firstRaw, firstPresent, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨secondRaw, secondPresent, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨firstValue, rfl, firstRelated⟩ := agrees.readEntry firstFound firstPresent
  obtain ⟨secondValue, rfl, secondRelated⟩ := agrees.readEntry secondFound secondPresent
  change ((Dialect.Law.binaryOf mnemonic firstTy secondTy result).bind fun decoded =>
    (Semantics.Symbolic.Eval.binary decoded firstValue secondValue).bind fun answers =>
      some (answers.map fun answer => ⟨result, answer⟩)) = some tree at ran
  rw [named, Option.bind_some] at ran
  obtain ⟨answers, answered, same⟩ := Option.bind_eq_some_iff.mp ran
  cases Option.some.inj same
  rw [Semantics.Draw.Decision.map_at]
  exact ⟨answers.at sample, rfl, binary_agrees op firstRelated secondRelated answered⟩

end RePPL.Choir.Law.Symbolic.Eval.Payload.Scalar
