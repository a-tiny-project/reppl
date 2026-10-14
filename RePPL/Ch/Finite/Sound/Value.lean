import RePPL.Ch.Finite.Representation
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! # Value soundness

Every pure Church value the checker accepts, evaluated over exact terms and
over the reals at represented environments, gives a representation of its real
value. At a numeric type that says the real value is the denotation of the
evaluated term, so the evaluator computes the real value itself.

Each arithmetic row closes by the smart constructor's denotation lemma
(`Term.denote_sum` and the rest). A comparison closes by `Term.lt?_sound`,
which the checker's acceptance makes available: the evaluator's answer at an
accepted comparison is the decision of the real one. A maximum or a minimum
reduction closes the same way at every comparison its fold makes.
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite

open RePPL.Ch.Semantics
open Problib.Measure Problib.Real Problib.Real.Construction Problib.Probability

/-! ### Option inversions -/

private theorem bind_eq_some {α β : Type} {source : Option α} {continuation : α → Option β}
    {result : β} (found : (source >>= continuation) = some result) :
    ∃ value, source = some value ∧ continuation value = some result := by
  cases source with
  | none => cases found
  | some value => exact ⟨value, rfl, found⟩

private theorem map_eq_some {α β : Type} {source : Option α} {function : α → β}
    {result : β} (found : source.map function = some result) :
    ∃ value, source = some value ∧ function value = result := by
  cases source with
  | none => cases found
  | some value => exact ⟨value, rfl, Option.some.inj found⟩

/-! ### Comparisons -/

/-- A Boolean indicator is the decision of any proposition equivalent to its
region's membership. -/
private theorem boolIndicator_eq_iff {α : Type} (region : Set α) (input : α) (answer : Bool)
    (iff : answer = true ↔ region input) : boolIndicator region input = answer := by
  unfold boolIndicator
  cases answer with
  | true => exact @decide_eq_true _ (Classical.propDecidable _) (iff.mp rfl)
  | false =>
      exact @decide_eq_false _ (Classical.propDecidable _)
        fun holds => Bool.false_ne_true (iff.mpr holds)

/-- At a decided comparison of terms, the real comparison answers the same. -/
theorem realLt_decided {left right : Term} {answer : Bool}
    (decided : Term.lt? left right = some answer) :
    Semantics.base.realLt left.denote right.denote = answer :=
  boolIndicator_eq_iff _ _ _ (Term.lt?_sound left right answer decided)

/-- At a decided comparison of unit-interval terms, the real comparison
answers the same. -/
theorem intervalLt_decided {left right : UnitTerm} {answer : Bool}
    (decided : Term.lt? left.val right.val = some answer) :
    Semantics.base.intervalLt ⟨left.val.denote, left.property⟩
        ⟨right.val.denote, right.property⟩ = answer :=
  boolIndicator_eq_iff _ _ _ (Term.lt?_sound left.val right.val answer decided)

/-- At a decided comparison of nonnegative terms, the comparison of the
nonnegative reals answers the same. -/
theorem nnrealLt_decided {left right : NNTerm} {answer : Bool}
    (decided : Term.lt? left.val right.val = some answer) :
    Semantics.base.nnrealLt left.denote right.denote = answer := by
  refine boolIndicator_eq_iff _ _ _ ((Term.lt?_sound left.val right.val answer decided).trans ?_)
  exact ⟨fun strict => ⟨Dedekind.le_of_lt strict, Dedekind.not_le_of_lt strict⟩,
    fun ordered => Dedekind.lt_of_not_le ordered.2⟩

/-! ### Reductions -/

/-- A refusing first-entry fold that answers is the plain fold, read through
any map that carries each answered step to the plain step. -/
theorem foldFirst?_map {α β : Type} {shape : Shape} (function : α → β)
    (step? : α → α → Option α) (step : β → β → β)
    (stepMap : ∀ entry total result, step? entry total = some result →
      function result = step (function entry) (function total))
    (empty : α) (tensor : Shape.Index shape → α) {value : α}
    (found : foldFirst? step? empty tensor = some value) :
    function value = Shape.foldFirst step (function empty) fun index => function (tensor index) := by
  unfold foldFirst? at found
  unfold Shape.foldFirst
  generalize Shape.enumerate shape = indices at found ⊢
  cases indices with
  | nil => cases found; rfl
  | cons first rest =>
      dsimp only at found ⊢
      induction rest generalizing value with
      | nil => cases found; rfl
      | cons index rest induction =>
          rw [List.foldr_cons] at found
          obtain ⟨total, totalFound, stepFound⟩ := Option.bind_eq_some_iff.mp found
          rw [List.foldr_cons, ← induction totalFound]
          exact stepMap _ _ _ stepFound

/-- A reduction whose comparisons decide is the reduction under any map that
preserves the operations a reduction combines with and agrees with every
comparison it decides. -/
@[trust_claim] theorem Reduction.apply?_map {α β : Type} {shape : Shape} (function : α → β)
    (add mul : α → α → α) (lt? : α → α → Option Bool) (zero one : α)
    (add' mul' : β → β → β) (lt' : β → β → Bool) (zero' one' : β)
    (addMap : ∀ left right, function (add left right) = add' (function left) (function right))
    (mulMap : ∀ left right, function (mul left right) = mul' (function left) (function right))
    (ltMap : ∀ left right answer, lt? left right = some answer →
      lt' (function left) (function right) = answer)
    (zeroMap : function zero = zero') (oneMap : function one = one')
    (op : Reduction) (tensor : Shape.Index shape → α) {value : α}
    (found : Reduction.apply? add mul lt? zero one op tensor = some value) :
    function value = op.apply add' mul' lt' zero' one' fun index => function (tensor index) := by
  cases op with
  | sum =>
      cases found
      show function ((Shape.enumerate shape).foldr _ zero) = (Shape.enumerate shape).foldr _ zero'
      rw [← zeroMap]
      induction Shape.enumerate shape with
      | nil => rfl
      | cons index rest induction => rw [List.foldr_cons, List.foldr_cons, addMap, induction]
  | prod =>
      cases found
      show function ((Shape.enumerate shape).foldr _ one) = (Shape.enumerate shape).foldr _ one'
      rw [← oneMap]
      induction Shape.enumerate shape with
      | nil => rfl
      | cons index rest induction => rw [List.foldr_cons, List.foldr_cons, mulMap, induction]
  | max =>
      unfold Reduction.apply? at found
      rw [← zeroMap]
      change function value = Shape.foldFirst
        (fun left right => bif lt' left right then right else left) (function zero)
        fun index => function (tensor index)
      refine foldFirst?_map function _ _ ?_ zero tensor found
      intro entry total result stepFound
      obtain ⟨less, decided, equal⟩ := map_eq_some stepFound
      subst equal
      rw [ltMap entry total less decided]
      cases less <;> rfl
  | min =>
      unfold Reduction.apply? at found
      rw [← zeroMap]
      change function value = Shape.foldFirst
        (fun left right => bif lt' left right then left else right) (function zero)
        fun index => function (tensor index)
      refine foldFirst?_map function _ _ ?_ zero tensor found
      intro entry total result stepFound
      obtain ⟨less, decided, equal⟩ := map_eq_some stepFound
      subst equal
      rw [ltMap entry total less decided]
      cases less <;> rfl

/-- A reduction whose comparisons decide is the reduction under the answers
they decide. -/
theorem Reduction.apply?_spec {α : Type} {shape : Shape} (add mul : α → α → α)
    (lt? : α → α → Option Bool) (zero one : α) (op : Reduction)
    (tensor : Shape.Index shape → α) {value : α}
    (found : Reduction.apply? add mul lt? zero one op tensor = some value) :
    value = op.apply add mul (fun left right => (lt? left right).getD false) zero one tensor :=
  Reduction.apply?_map id add mul lt? zero one add mul _ zero one (fun _ _ => rfl)
    (fun _ _ => rfl) (fun left right answer decided => by simp only [id, decided]; rfl)
    rfl rfl op tensor found

/-- A real reduction whose comparisons decide denotes the real reduction. -/
theorem realReduce_represents {shape : Shape} (op : Reduction)
    (tensor : Shape.Index shape → Term)
    (decided : reduceDecided op .real tensor = true) :
    Semantics.base.realReduce op (fun index => (tensor index).denote) =
      (base.realReduce op tensor).denote := by
  obtain ⟨value, found⟩ := Option.isSome_iff_exists.mp decided
  rw [show base.realReduce op tensor = value from
    (Reduction.apply?_spec _ _ _ _ _ op tensor found).symm]
  exact (Reduction.apply?_map Term.denote _ _ _ _ _ _ _ _ _ _
    Term.denote_sum Term.denote_product (fun _ _ _ decided => realLt_decided decided)
    rfl rfl op tensor found).symm

/-- A nonnegative reduction whose comparisons decide denotes the nonnegative
reduction. -/
theorem nnrealReduce_represents {shape : Shape} (op : Reduction)
    (tensor : Shape.Index shape → NNTerm)
    (decided : reduceDecided op .nnreal tensor = true) :
    Semantics.base.nnrealReduce op (fun index => (tensor index).denote) =
      (base.nnrealReduce op tensor).denote := by
  obtain ⟨value, found⟩ := Option.isSome_iff_exists.mp decided
  rw [show base.nnrealReduce op tensor = value from
    (Reduction.apply?_spec _ _ _ _ _ op tensor found).symm]
  exact (Reduction.apply?_map NNTerm.denote _ _ _ _ _ _ _ _ _ _
    NNTerm.denote_add NNTerm.denote_mul (fun _ _ _ decided => nnrealLt_decided decided)
    (NNTerm.denote_ofNNRat 0) (NNTerm.denote_ofNNRat 1) op tensor found).symm

/-! ### Literals -/

/-- A literal represents its own meaning, with any certificate: its entries are
rationals and shared discrete values, which both bases read through their
literal fields. -/
@[trust_claim] theorem literal_represents : {ty : Ty} → (kind : LiteralType ty) → (value : kind.Carrier) →
    (cert : Cert ty) →
    Represents ty (kind.denote base value) cert (kind.denote Semantics.base value)
  | _, .bool, _, _ | _, .nat, _, _ | _, .real, _, _ | _, .index _, _, _ => rfl
  | _, .nnreal, value, _ => (NNTerm.denote_ofNNRat value).symm
  | _, .positive, _, _ => Subtype.ext rfl
  | _, .unitInterval, _, _ => Subtype.ext rfl
  | _, .product left right, value, cert =>
      ⟨literal_represents left value.1 cert.1, literal_represents right value.2 cert.2⟩
  | _, .tensor _ element, value, cert => fun index =>
      literal_represents element (value.apply index) (cert index)

/-- Checked index arithmetic is a value of shared discrete carriers, so it
represents itself. -/
private theorem checked_represents_self {extent : Nat}
    (value : (Checked extent).denote base) (cert : Cert (Checked extent)) :
    Represents (Checked extent) value cert value := by
  rcases value with (value | value) | value <;> exact rfl

/-! ### Folds -/

/-- A certified right fold computes the right fold, and represents the right
fold of the represented list under the represented step. -/
theorem foldCert_represents {element result : Ty}
    (step : element.denote base → result.denote base → result.denote base)
    (stepCert : Cert (.arrow element (.arrow result result)))
    (realStep : element.denote Semantics.base → result.denote Semantics.base →
      result.denote Semantics.base)
    (stepRepresented : Represents (.arrow element (.arrow result result)) step stepCert realStep)
    (initial : result.denote base) (initialCert : Cert result)
    (realInitial : result.denote Semantics.base)
    (initialRepresented : Represents result initial initialCert realInitial)
    (fallback : Cert element) :
    (values : List (element.denote base)) → (certs : List (Cert element)) →
      (realValues : List (element.denote Semantics.base)) →
      ListRepresents (Represents element) fallback values certs realValues →
      ∀ folded, foldCert step stepCert initial initialCert fallback values certs = some folded →
        folded.1 = values.foldr step initial ∧
          Represents result folded.1 folded.2 (realValues.foldr realStep realInitial)
  | [], _, [], _, folded, found => by
      cases found
      exact ⟨rfl, initialRepresented⟩
  | [], _, _ :: _, listed, _, _ => listed.elim
  | _ :: _, _, [], listed, _, _ => listed.elim
  | value :: values, certs, realValue :: realValues, listed, folded, found => by
      obtain ⟨rest, restFound, found⟩ := bind_eq_some found
      obtain ⟨partialCert, partialFound, found⟩ := bind_eq_some found
      obtain ⟨cert, certFound, found⟩ := bind_eq_some found
      cases found
      obtain ⟨restEqual, restRepresented⟩ := foldCert_represents step stepCert realStep
        stepRepresented initial initialCert realInitial initialRepresented fallback values
        certs.tail realValues listed.2 rest restFound
      refine ⟨congrArg (step value) restEqual, ?_⟩
      exact stepRepresented value _ realValue listed.1 partialCert partialFound rest.1 rest.2
        (realValues.foldr realStep realInitial) restRepresented cert certFound

/-! ### The fundamental lemma -/

/-- Representation of a judgment's value at a pair of environments, wherever
the checker accepts it. Code has no value denotation on either side, so it is
represented trivially. -/
def JudgmentRepresents {context : Ctx} : (judgment : Judgment) →
    JDen base context judgment → JCheck context judgment → Env base context →
    EnvCert context → JDen Semantics.base context judgment → Env Semantics.base context → Prop
  | .val ty, exact, checked, exactEnvironment, certs, real, realEnvironment =>
      ∀ cert, checked exactEnvironment certs = some cert →
        Represents ty (exact exactEnvironment) cert (real realEnvironment)
  | .args types, exact, checked, exactEnvironment, certs, real, realEnvironment =>
      ∀ cert, checked exactEnvironment certs = some cert →
        ArgsRepresents types (exact exactEnvironment) cert (real realEnvironment)
  | .code _ _, _, _, _, _, _, _ => True

/-! ### Operations -/

/-- A floor the representation decides is the floor of the term's real. -/
@[trust_claim] theorem natFloor?_sound {term : Term} {n : Nat} (found : term.natFloor? = some n) :
    Semantics.natFloor term.denote = n := by
  unfold Term.natFloor? at found
  split at found
  · cases found
    exact Semantics.natFloor_ofRat _
  · obtain ⟨interval, enclosed, decided⟩ := Option.bind_eq_some_iff.mp found
    split at decided
    · rename_i below
      cases decided
      have member := Term.enclose?_sound _ enclosed
      obtain ⟨_, lower⟩ := Semantics.floor_bracket interval.lo
      refine (Semantics.natFloor_eq_iff _ _).mpr
        ⟨Dedekind.lt_of_le_of_lt member.2 ((Dedekind.ofRat_lt_iff _ _).mpr below),
          fun m less fallen => ?_⟩
      exact Dedekind.not_le_of_lt fallen
        (Dedekind.le_trans ((Dedekind.ofRat_le_iff _ _).mpr (lower m less)) member.1)
    · cases decided

/-- A unary operation's exact evaluation at a represented operand represents
its real evaluation, under any certificate, since its result is a scalar. -/
@[trust_claim] theorem UnaryOp.represents {operand result : Ty} (op : UnaryOp operand result)
    {value : operand.denote base} {realValue : operand.denote Semantics.base}
    {operandCert : Cert operand} (cert : Cert result)
    (represented : Represents operand value operandCert realValue)
    (decided : UnaryOp.decided op value = true) :
    Represents result (op.eval base value) cert (op.eval Semantics.base realValue) := by
  cases op
  case natToReal =>
    have equal : value = realValue := represented
    subst realValue
    rfl
  all_goals have equal : realValue = _ := represented; subst equal
  case intervalToReal => rfl
  case toNNReal => exact (NNTerm.denote_clamp value).symm
  case nnrealToReal => rfl
  case positiveToReal => rfl
  case positiveToNNReal => exact NNReal.ext rfl
  case intervalToNNReal => exact NNReal.ext rfl
  case realNeg => exact (Term.denote_negation value).symm
  case positiveSqrt => exact Subtype.ext (Term.denote_root value.val).symm
  case expPositive => exact Subtype.ext (Term.denote_exponential value).symm
  case logPositive => exact (Term.denote_logarithm value.val).symm
  case lgamma => rfl
  case sin => rfl
  case cos => rfl
  case atan => rfl
  case normalCdf => rfl
  case logNormalCdf => rfl
  case log1p =>
    exact ((Term.denote_logarithm (Term.sum (.rat 1) value)).trans
      (congrArg Problib.Analysis.Logarithm.logIntegral (Term.denote_sum (.rat 1) value))).symm
  case natFloor =>
    obtain ⟨n, found⟩ := Option.isSome_iff_exists.mp decided
    show Option.getD (Term.natFloor? value) 0 = Semantics.natFloor (Term.denote value)
    rw [found, natFloor?_sound found]
    rfl
  case toPositive =>
    obtain ⟨answer, decision⟩ := Option.isSome_iff_exists.mp decided
    show Represents (.sum .unit .positive) (PosTerm.guard value) cert
      (Semantics.toPositive value.denote)
    cases answer with
    | true =>
        obtain ⟨positive, guarded⟩ := PosTerm.guard_of_positive decision
        rw [guarded, Semantics.toPositive_of_positive positive]
        rfl
    | false =>
        obtain ⟨guarded, notPositive⟩ := PosTerm.guard_of_not_positive decision
        rw [guarded, Semantics.toPositive_of_not_positive notPositive]
        rfl

/-- A binary operation's exact evaluation at represented operands represents
its real evaluation where `base` decides it: a comparison's answer is then the
real one, and every other operation is a term's smart constructor. -/
@[trust_claim] theorem BinaryOp.represents {left right result : Ty}
    (op : BinaryOp left right result)
    {leftValue : left.denote base} {rightValue : right.denote base}
    {leftReal : left.denote Semantics.base} {rightReal : right.denote Semantics.base}
    {leftCert : Cert left} {rightCert : Cert right} (cert : Cert result)
    (leftRepresented : Represents left leftValue leftCert leftReal)
    (rightRepresented : Represents right rightValue rightCert rightReal)
    (decided : BinaryOp.decided op leftValue rightValue = true) :
    Represents result (op.eval base leftValue rightValue) cert
      (op.eval Semantics.base leftReal rightReal) := by
  cases op <;> try (have leftEqual : leftReal = _ := leftRepresented
                    have rightEqual : rightReal = _ := rightRepresented
                    subst leftEqual rightEqual)
  case intervalLt =>
    obtain ⟨answer, decision⟩ := Option.isSome_iff_exists.mp decided
    show (Term.lt? leftValue.val rightValue.val).getD false = _
    rw [decision]
    exact (intervalLt_decided decision).symm
  case realLt =>
    obtain ⟨answer, decision⟩ := Option.isSome_iff_exists.mp decided
    show (Term.lt? leftValue rightValue).getD false = _
    rw [decision]
    exact (realLt_decided decision).symm
  case realAdd => exact (Term.denote_sum leftValue rightValue).symm
  case realMul => exact (Term.denote_product leftValue rightValue).symm
  case realSub => exact (Term.denote_difference leftValue rightValue).symm
  case realDiv => exact (Term.denote_quotient leftValue rightValue).symm
  case nnrealAdd => exact (NNTerm.denote_add leftValue rightValue).symm
  case nnrealMul => exact (NNTerm.denote_mul leftValue rightValue).symm
  case positiveAdd => exact Subtype.ext (Term.denote_sum leftValue.val rightValue.val).symm
  case positiveAddNNReal =>
    exact Subtype.ext (Term.denote_sum leftValue.val rightValue.val).symm
  case positiveMul => exact Subtype.ext (Term.denote_product leftValue.val rightValue.val).symm
  case positiveDiv => exact Subtype.ext (Term.denote_quotient leftValue.val rightValue.val).symm
  case realDivPositive => exact (Term.denote_quotient leftValue rightValue.val).symm
  case natEq | natAdd | natSub | natLt =>
    have leftEqual : _ = leftReal := leftRepresented
    have rightEqual : _ = rightReal := rightRepresented
    subst leftEqual rightEqual
    rfl

/-- Every pure phrase the checker accepts, evaluated over exact terms and over
the reals at represented environments, gives a representation of its real
value. Acceptance is what makes each comparison's answer the real one. -/
@[trust_claim] theorem eval_represents {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment)
    (pure : Pure phrase) (exact : Env base context) (certs : EnvCert context)
    (real : Env Semantics.base context) (represented : EnvRepresents context exact certs real) :
    JudgmentRepresents judgment (phrase.eval base pure) (check phrase pure) exact certs
      (phrase.eval Semantics.base pure) real := by
  induction phrase with
  | var boundVar =>
      intro cert found
      simp only [check] at found
      cases found
      exact lookup_represents boundVar exact certs real represented
  | unit | bool | atom | nat | real => intro _ _; rfl
  | nnrat value => intro _ _; exact (NNTerm.denote_ofNNRat value).symm
  | positive | interval => intro _ _; exact Subtype.ext rfl
  | literal form value => intro cert _; exact literal_represents form.kind value cert
  | argsNil => intro _ _; trivial
  | ret | realFn | prim | lift | bind | score | normalize | sumCases | superpose | mem | vmap
    | force | recur => trivial
  | thunk => nomatch pure
  | nullary op =>
      cases op
      intro _ _
      exact rfl
  | atomEq left right leftIH rightIH =>
      intro cert found
      simp only [check] at found
      obtain ⟨leftCert, leftFound, found⟩ := bind_eq_some found
      obtain ⟨rightCert, rightFound, _⟩ := bind_eq_some found
      have leftEqual := leftIH (Pure.left pure) exact certs real represented leftCert leftFound
      have rightEqual := rightIH (Pure.right pure) exact certs real represented rightCert
        rightFound
      simp only [Represents, Phrase.eval] at leftEqual rightEqual ⊢
      rw [leftEqual, rightEqual]
  | indexEq left right leftIH rightIH =>
      intro cert found
      simp only [check] at found
      obtain ⟨leftCert, leftFound, found⟩ := bind_eq_some found
      obtain ⟨rightCert, rightFound, _⟩ := bind_eq_some found
      have leftEqual := leftIH (Pure.left pure) exact certs real represented leftCert leftFound
      have rightEqual := rightIH (Pure.right pure) exact certs real represented rightCert
        rightFound
      simp only [Represents, Phrase.eval] at leftEqual rightEqual ⊢
      rw [leftEqual, rightEqual]
  | indexArith op left right leftIH rightIH =>
      intro cert found
      simp only [check] at found
      obtain ⟨leftCert, leftFound, found⟩ := bind_eq_some found
      obtain ⟨rightCert, rightFound, _⟩ := bind_eq_some found
      have leftEqual := leftIH (Pure.left pure) exact certs real represented leftCert leftFound
      have rightEqual := rightIH (Pure.right pure) exact certs real represented rightCert
        rightFound
      simp only [Represents, Phrase.eval] at leftEqual rightEqual ⊢
      rw [leftEqual, rightEqual]
      exact checked_represents_self _ cert
  | pair left right leftIH rightIH =>
      intro cert found
      simp only [check] at found
      obtain ⟨leftCert, leftFound, found⟩ := bind_eq_some found
      obtain ⟨rightCert, rightFound, found⟩ := bind_eq_some found
      cases found
      exact ⟨leftIH (Pure.left pure) exact certs real represented leftCert leftFound,
        rightIH (Pure.right pure) exact certs real represented rightCert rightFound⟩
  | projectFirst child induction =>
      intro cert found
      simp only [check] at found
      obtain ⟨childCert, childFound, equal⟩ := map_eq_some found
      subst equal
      exact (induction (Pure.right (Pure.right pure)) exact certs real represented childCert
        childFound).1
  | projectSecond child induction =>
      intro cert found
      simp only [check] at found
      obtain ⟨childCert, childFound, equal⟩ := map_eq_some found
      subst equal
      exact (induction (Pure.right (Pure.right pure)) exact certs real represented childCert
        childFound).2
  | inl child induction =>
      intro cert found
      simp only [check] at found
      obtain ⟨childCert, childFound, equal⟩ := map_eq_some found
      subst equal
      exact induction (Pure.right (Pure.right pure)) exact certs real represented childCert
        childFound
  | inr child induction =>
      intro cert found
      simp only [check] at found
      obtain ⟨childCert, childFound, equal⟩ := map_eq_some found
      subst equal
      exact induction (Pure.right (Pure.right pure)) exact certs real represented childCert
        childFound
  | valueSumCases scrutinee left right scrutineeIH leftIH rightIH =>
      intro cert found
      simp only [check] at found
      obtain ⟨scrutineeCert, scrutineeFound, found⟩ := bind_eq_some found
      have agreement := scrutineeIH (Pure.left pure) exact certs real represented scrutineeCert
        scrutineeFound
      simp only [Phrase.eval]
      revert found agreement
      generalize scrutinee.eval base (Pure.left pure) exact = exactValue
      generalize scrutinee.eval Semantics.base (Pure.left pure) real = realValue
      intro found agreement
      cases exactValue with
      | inl exactValue =>
          cases realValue with
          | inl realValue =>
              exact leftIH (Pure.left (Pure.right pure)) (exactValue, exact)
                (scrutineeCert.1, certs) (realValue, real) ⟨agreement, represented⟩ cert found
          | inr _ => exact agreement.elim
      | inr exactValue =>
          cases realValue with
          | inl _ => exact agreement.elim
          | inr realValue =>
              exact rightIH (Pure.right (Pure.right pure)) (exactValue, exact)
                (scrutineeCert.2, certs) (realValue, real) ⟨agreement, represented⟩ cert found
  | lam body induction =>
      intro cert found
      simp only [check] at found
      cases found
      intro exactArgument argumentCert realArgument argumentRepresented resultCert resultFound
      exact induction (Pure.right (Pure.right pure)) (exactArgument, exact)
        (argumentCert, certs) (realArgument, real) ⟨argumentRepresented, represented⟩
        resultCert resultFound
  | app function argument functionIH argumentIH =>
      intro cert found
      simp only [check] at found
      obtain ⟨functionCert, functionFound, found⟩ := bind_eq_some found
      obtain ⟨argumentCert, argumentFound, found⟩ := bind_eq_some found
      exact functionIH (Pure.left pure) exact certs real represented functionCert functionFound
        _ argumentCert _
        (argumentIH (Pure.right pure) exact certs real represented argumentCert argumentFound)
        cert found
  | ite condition left right conditionIH leftIH rightIH =>
      intro cert found
      simp only [check] at found
      obtain ⟨conditionCert, conditionFound, found⟩ := bind_eq_some found
      have equal : condition.eval base (Pure.left pure) exact =
          condition.eval Semantics.base (Pure.left pure) real :=
        conditionIH (Pure.left pure) exact certs real represented conditionCert conditionFound
      simp only [Phrase.eval]
      rw [← equal]
      revert found
      cases condition.eval base (Pure.left pure) exact <;> intro found
      · exact rightIH (Pure.right (Pure.right pure)) exact certs real represented cert found
      · exact leftIH (Pure.left (Pure.right pure)) exact certs real represented cert found
  | binary op left right leftIH rightIH =>
      intro cert found
      simp only [check] at found
      obtain ⟨leftCert, leftFound, found⟩ := bind_eq_some found
      obtain ⟨rightCert, rightFound, found⟩ := bind_eq_some found
      have decided : BinaryOp.decided op (left.eval base (Pure.left pure) exact)
          (right.eval base (Pure.right pure) exact) = true := by
        revert found
        split
        · intro _; assumption
        · intro found; cases found
      show Represents _ (op.eval base (left.eval base (Pure.left pure) exact)
          (right.eval base (Pure.right pure) exact)) cert
        (op.eval Semantics.base (left.eval Semantics.base (Pure.left pure) real)
          (right.eval Semantics.base (Pure.right pure) real))
      exact BinaryOp.represents op cert
        (leftIH (Pure.left pure) exact certs real represented leftCert leftFound)
        (rightIH (Pure.right pure) exact certs real represented rightCert rightFound) decided
  | unary op child childIH =>
      intro cert found
      simp only [check] at found
      obtain ⟨childCert, childFound, found⟩ := bind_eq_some found
      have decided : UnaryOp.decided op (child.eval base pure exact) = true := by
        revert found
        split
        · intro _; assumption
        · intro found; cases found
      show Represents _ (op.eval base (child.eval base pure exact)) cert
        (op.eval Semantics.base (child.eval Semantics.base pure real))
      exact UnaryOp.represents op cert
        (childIH pure exact certs real represented childCert childFound) decided
  | reduce op numeric tensor tensorIH =>
      intro cert found
      simp only [check] at found
      obtain ⟨tensorCert, tensorFound, found⟩ := bind_eq_some found
      have entries := tensorIH pure exact certs real represented tensorCert tensorFound
      have decided : reduceDecided op numeric (tensor.eval base pure exact) = true := by
        revert found
        split
        · intro _; assumption
        · intro found; cases found
      show Represents _ (base.reduce op numeric (tensor.eval base pure exact)) cert
        (Semantics.base.reduce op numeric (tensor.eval Semantics.base pure real))
      generalize tensor.eval base pure exact = values at entries decided ⊢
      generalize tensor.eval Semantics.base pure real = realValues at entries ⊢
      clear tensorIH tensorFound found
      cases numeric with
      | real =>
          have equal : realValues = fun index => (values index).denote :=
            funext fun index => entries index
          subst equal
          exact realReduce_represents op values decided
      | nnreal =>
          have equal : realValues = fun index => (values index).denote :=
            funext fun index => entries index
          subst equal
          exact nnrealReduce_represents op values decided
  | tabulate body induction =>
      intro cert found
      simp only [check] at found
      revert found
      split
      · rename_i every
        intro found
        cases found
        intro index
        have listed := List.all_eq_true.mp every index (Shape.mem_enumerate _ index)
        obtain ⟨indexCert, indexFound⟩ := Option.isSome_iff_exists.mp listed
        have indexRepresented := induction pure (index, exact) ((), certs) (index, real)
          ⟨rfl, represented⟩ indexCert indexFound
        show Represents _ (body.eval base pure (index, exact)) _
          (body.eval Semantics.base pure (index, real))
        split
        · dsimp only
          rw [indexFound]
          exact indexRepresented
        · rename_i plain
          exact represents_cert_irrelevant _ (Bool.eq_false_iff.mpr plain) _ _ _ _
            indexRepresented
      · intro found
        cases found
  | tensorIndex tensor index tensorIH indexIH =>
      intro cert found
      simp only [check] at found
      obtain ⟨tensorCert, tensorFound, found⟩ := bind_eq_some found
      obtain ⟨indexCert, indexFound, found⟩ := bind_eq_some found
      cases found
      have equal := indexIH (Pure.right pure) exact certs real represented indexCert indexFound
      have entries := tensorIH (Pure.left pure) exact certs real represented tensorCert
        tensorFound
      simp only [Represents, Phrase.eval] at equal ⊢
      rw [← equal]
      exact entries _
  | listNil =>
      intro cert found
      simp only [check] at found
      cases found
      trivial
  | listCons head tail headIH tailIH =>
      intro cert found
      simp only [check] at found
      obtain ⟨headCert, headFound, found⟩ := bind_eq_some found
      obtain ⟨tailCert, tailFound, found⟩ := bind_eq_some found
      cases found
      exact ⟨headIH (Pure.left pure) exact certs real represented headCert headFound,
        tailIH (Pure.right pure) exact certs real represented tailCert tailFound⟩
  | listView child induction =>
      intro cert found
      simp only [check] at found
      obtain ⟨listCert, listFound, found⟩ := bind_eq_some found
      cases found
      have listed := induction pure exact certs real represented listCert listFound
      simp only [Phrase.eval]
      revert listed
      generalize child.eval base pure exact = values
      generalize child.eval Semantics.base pure real = realValues
      intro listed
      cases values with
      | nil =>
          cases realValues with
          | nil => exact rfl
          | cons _ _ => exact listed.elim
      | cons head tail =>
          cases realValues with
          | nil => exact listed.elim
          | cons realHead realTail => exact listed
  | listFold step initial values stepIH initialIH valuesIH =>
      intro cert found
      simp only [check] at found
      obtain ⟨stepCert, stepFound, found⟩ := bind_eq_some found
      obtain ⟨initialCert, initialFound, found⟩ := bind_eq_some found
      obtain ⟨valuesCert, valuesFound, found⟩ := bind_eq_some found
      obtain ⟨folded, foldFound, found⟩ := bind_eq_some found
      cases found
      obtain ⟨foldEqual, foldRepresented⟩ := foldCert_represents _ stepCert _
        (stepIH (Pure.left pure) exact certs real represented stepCert stepFound) _ initialCert _
        (initialIH (Pure.left (Pure.right pure)) exact certs real represented initialCert
          initialFound)
        valuesCert.1 _ valuesCert.2 _
        (valuesIH (Pure.right (Pure.right pure)) exact certs real represented valuesCert
          valuesFound)
        folded foldFound
      show Represents _ ((values.eval base (Pure.right (Pure.right pure)) exact).foldr
          (step.eval base (Pure.left pure) exact)
          (initial.eval base (Pure.left (Pure.right pure)) exact)) _ _
      rw [← foldEqual]
      exact foldRepresented
  | argsCons first rest firstIH restIH =>
      intro cert found
      simp only [check] at found
      obtain ⟨firstCert, firstFound, found⟩ := bind_eq_some found
      obtain ⟨restCert, restFound, found⟩ := bind_eq_some found
      cases found
      exact ⟨firstIH (Pure.left pure) exact certs real represented firstCert firstFound,
        restIH (Pure.right pure) exact certs real represented restCert restFound⟩

end RePPL.Ch.Finite
