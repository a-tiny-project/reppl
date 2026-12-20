module
public import RePPL.Ch.Syntax.FirstOrderDecision
import RePPL.Ch.Syntax.Type.WalkSimp
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Exact.Representation.Data
import RePPL.Ch.Syntax.Notation
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Exact.Representation.Value

open RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Space RePPL.Ch.Syntax RePPL.Ch.Syntax.FirstOrderDecision
open RePPL.Ch.Syntax.FirstOrder hiding index real tensor
open Probability.Measure Probability.Real Probability.Real.Construction Probability.Discrete

private theorem bind_eq_some {α β : Type} {source : Option α} {continuation : α → Option β}
    {result : β} (found : (source >>= continuation) = some result) :
    ∃ value, source = some value ∧ continuation value = some result := by
  cases source with
  | none => cases found
  | some value => exact ⟨value, rfl, found⟩

private theorem map_eq_some {α β : Type} {source : Option α} {function : α → β} {result : β}
    (found : source.map function = some result) :
    ∃ value, source = some value ∧ function value = result := by
  cases source with
  | none => cases found
  | some value => exact ⟨value, rfl, Option.some.inj found⟩

private theorem boolIndicator_eq_iff {α : Type} (region : Set α) (input : α) (answer : Bool)
    (iff : answer = true ↔ region input) : boolIndicator region input = answer := by
  unfold boolIndicator
  cases answer with
  | true => exact @decide_eq_true _ (Classical.propDecidable _) (iff.mp rfl)
  | false =>
      exact @decide_eq_false _ (Classical.propDecidable _) fun holds =>
        Bool.false_ne_true (iff.mpr holds)

theorem realLt_decided {left right : Term} {answer : Bool}
    (decided : Term.lt? left right = some answer) : base.lt left.denote right.denote = answer :=
  boolIndicator_eq_iff _ _ _ (Term.lt?_sound left right answer decided)

theorem foldFirst?_map {α β : Type} {shape : Type.Shape} (function : α → β)
    (step? : α → α → Option α) (step : β → β → β)
    (stepMap : ∀ entry total result,
      step? entry total = some result → function result = step (function entry) (function total))
    (empty : α) (tensor : Type.Shape.Index shape → α) {value : α}
    (found : Check.foldFirst? step? empty tensor = some value) :
    function value = Type.Shape.foldFirst step (function empty) fun index =>
      function (tensor index) := by
  unfold Check.foldFirst? at found
  unfold Type.Shape.foldFirst
  generalize Type.Shape.enumerate shape = indices at found ⊢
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

@[trust_claim] theorem Reduction.apply?_map {α β : Type} {shape : Type.Shape} (function : α → β)
    (add mul : α → α → α) (lt? : α → α → Option Bool) (zero one : α) (add' mul' : β → β → β)
    (lt' : β → β → Bool) (zero' one' : β)
    (addMap : ∀ left right, function (add left right) = add' (function left) (function right))
    (mulMap : ∀ left right, function (mul left right) = mul' (function left) (function right))
    (ltMap : ∀ left right answer,
      lt? left right = some answer → lt' (function left) (function right) = answer)
    (zeroMap : function zero = zero') (oneMap : function one = one') (op : Core.Reduction)
    (tensor : Type.Shape.Index shape → α) {value : α}
    (found : Check.Reduction.apply? add mul lt? zero one op tensor = some value) :
    function value = op.apply add' mul' lt' zero' one' fun index => function (tensor index) := by
  cases op with
  | sum =>
      cases found
      show function ((Type.Shape.enumerate shape).foldr _ zero) =
        (Type.Shape.enumerate shape).foldr _ zero'
      rw [← zeroMap]
      induction Type.Shape.enumerate shape with
      | nil => rfl
      | cons index rest induction => rw [List.foldr_cons, List.foldr_cons, addMap, induction]
  | prod =>
      cases found
      show function ((Type.Shape.enumerate shape).foldr _ one) =
        (Type.Shape.enumerate shape).foldr _ one'
      rw [← oneMap]
      induction Type.Shape.enumerate shape with
      | nil => rfl
      | cons index rest induction => rw [List.foldr_cons, List.foldr_cons, mulMap, induction]
  | max =>
      unfold Check.Reduction.apply? at found
      rw [← zeroMap]
      change function value = Type.Shape.foldFirst
        (fun left right => bif lt' left right then right else left) (function zero)
        fun index => function (tensor index)
      refine foldFirst?_map function _ _ ?_ zero tensor found
      intro entry total result stepFound
      obtain ⟨less, decided, equal⟩ := map_eq_some stepFound
      subst equal
      rw [ltMap entry total less decided]
      cases less <;> rfl
  | min =>
      unfold Check.Reduction.apply? at found
      rw [← zeroMap]
      change function value = Type.Shape.foldFirst
        (fun left right => bif lt' left right then left else right) (function zero)
        fun index => function (tensor index)
      refine foldFirst?_map function _ _ ?_ zero tensor found
      intro entry total result stepFound
      obtain ⟨less, decided, equal⟩ := map_eq_some stepFound
      subst equal
      rw [ltMap entry total less decided]
      cases less <;> rfl

theorem Reduction.apply?_spec {α : Type} {shape : Type.Shape} (add mul : α → α → α)
    (lt? : α → α → Option Bool) (zero one : α) (op : Core.Reduction)
    (tensor : Type.Shape.Index shape → α) {value : α}
    (found : Check.Reduction.apply? add mul lt? zero one op tensor = some value) :
    value = op.apply add mul (fun left right => (lt? left right).getD false) zero one tensor :=
  Reduction.apply?_map id add mul lt? zero one add mul _ zero one (fun _ _ => rfl) (fun _ _ => rfl)
    (fun left right answer decided => by simp only [id, decided]; rfl) rfl rfl op tensor found

theorem Reduction.apply_map {α β : Type} {shape : Type.Shape} (function : α → β)
    (add mul : α → α → α) (lt : α → α → Bool) (zero one : α) (add' mul' : β → β → β)
    (lt' : β → β → Bool) (zero' one' : β)
    (addMap : ∀ x y, function (add x y) = add' (function x) (function y))
    (mulMap : ∀ x y, function (mul x y) = mul' (function x) (function y))
    (ltMap : ∀ x y, lt x y = lt' (function x) (function y)) (zeroMap : function zero = zero')
    (oneMap : function one = one') (op : Core.Reduction) (tensor : Type.Shape.Index shape → α) :
    function (op.apply add mul lt zero one tensor) =
      op.apply add' mul' lt' zero' one' (fun index => function (tensor index)) := by
  cases op <;> simp only [Core.Reduction.apply, Type.Shape.fold, Type.Shape.foldFirst]
  · rw [← zeroMap]
    induction Type.Shape.enumerate shape with
    | nil => rfl
    | cons head tail ih => simp only [List.foldr_cons, addMap, ih]
  · generalize Type.Shape.enumerate shape = indices
    cases indices with
    | nil => exact zeroMap
    | cons first rest =>
        induction rest with
        | nil => rfl
        | cons head tail ih =>
            dsimp only at ih ⊢
            rw [List.foldr_cons, List.foldr_cons, ltMap, ← ih]
            cases lt' (function (tensor head)) (function (List.foldr _ (tensor first) tail)) <;> rfl
  · generalize Type.Shape.enumerate shape = indices
    cases indices with
    | nil => exact zeroMap
    | cons first rest =>
        induction rest with
        | nil => rfl
        | cons head tail ih =>
            dsimp only at ih ⊢
            rw [List.foldr_cons, List.foldr_cons, ltMap, ← ih]
            cases lt' (function (tensor head)) (function (List.foldr _ (tensor first) tail)) <;> rfl
  · rw [← oneMap]
    induction Type.Shape.enumerate shape with
    | nil => rfl
    | cons head tail ih => simp only [List.foldr_cons, mulMap, ih]

theorem realReduce_represents {shape : Type.Shape} (op : Core.Reduction) (d : Type.Domain)
    (row : Type.Domain.numericRow d = true) (tensor : Type.Shape.Index shape → Core.base.Refined d)
    (decided : Check.reduceDecided op (.real d row) tensor = true) :
    base.reduce op (.real d row)
        (fun index => ⟨(tensor index).val.denote, (tensor index).property⟩) =
      ⟨(Core.base.reduce op (.real d row) tensor).val.denote,
        (Core.base.reduce op (.real d row) tensor).property⟩ := by
  obtain ⟨value, found⟩ := Option.isSome_iff_exists.mp decided
  apply Subtype.ext
  have exactMap : (Core.base.reduceAt op d row tensor).val =
      op.apply Core.base.add Core.base.mul Core.base.lt (Core.base.rat 0) (Core.base.rat 1)
        (fun index => (tensor index).val) :=
    Reduction.apply_map (fun x : Core.base.Refined d => x.val) _ _ _ _ _ _ _ _ _ _ (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl op tensor
  have realMap := Reduction.apply?_map Term.denote _ _ _ _ _ _ _ _ _ _ Term.denote_sum
    Term.denote_product (fun _ _ _ decided => realLt_decided decided) rfl rfl op
    (fun index => (tensor index).val) found
  have plainMap : (base.reduceAt op d row
        (fun index => ⟨(tensor index).val.denote, (tensor index).property⟩)).val =
      op.apply base.add base.mul base.lt (base.rat 0) (base.rat 1)
        (fun index => (tensor index).val.denote) :=
    Reduction.apply_map (fun x : base.Refined d => x.val) _ _ _ _ _ _ _ _ _ _ (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl op _
  exact plainMap.trans (realMap.symm.trans
    (congrArg Term.denote ((Reduction.apply?_spec _ _ _ _ _ op _ found).trans exactMap.symm)))

theorem realDotGeneral_represents {lhsShape rhsShape outShape : Type.Shape}
    (spec : Core.DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (d : Type.Domain) (row : Type.Domain.numericRow d = true)
    (lhs : Type.Shape.Index lhsShape → Core.base.Refined d)
    (rhs : Type.Shape.Index rhsShape → Core.base.Refined d)
    (outIdx : Type.Shape.Index outShape) :
    base.dotGeneralAt spec valid d row
        (fun index => ⟨(lhs index).val.denote, (lhs index).property⟩)
        (fun index => ⟨(rhs index).val.denote, (rhs index).property⟩) outIdx =
      ⟨(Core.base.dotGeneralAt spec valid d row lhs rhs outIdx).val.denote,
        (Core.base.dotGeneralAt spec valid d row lhs rhs outIdx).property⟩ := by
  let terms : Type.Shape.Index (spec.contractShape lhsShape) → Core.base.Refined d :=
    fun kIdx =>
      let left := lhs (spec.lhsIndex valid outIdx kIdx)
      let right := rhs (spec.rhsIndex valid outIdx kIdx)
      ⟨Core.base.mul left.val right.val,
        Core.base.mul_mem (Type.Domain.numeric_mul row) left.property right.property⟩
  have reduced := realReduce_represents .sum d row terms rfl
  have eqTerms :
      (fun kIdx =>
        let left : base.Refined d :=
          ⟨(lhs (spec.lhsIndex valid outIdx kIdx)).val.denote,
            (lhs (spec.lhsIndex valid outIdx kIdx)).property⟩
        let right : base.Refined d :=
          ⟨(rhs (spec.rhsIndex valid outIdx kIdx)).val.denote,
            (rhs (spec.rhsIndex valid outIdx kIdx)).property⟩
        (⟨base.mul left.val right.val,
          base.mul_mem (Type.Domain.numeric_mul row) left.property right.property⟩ : base.Refined d)) =
      (fun kIdx => ⟨(terms kIdx).val.denote, (terms kIdx).property⟩) := by
    funext kIdx
    exact Subtype.ext (Term.denote_product _ _).symm
  show base.reduceAt .sum d row _ = _
  rw [eqTerms]
  exact reduced

theorem realScatterAdd_represents {targetShape updateShape : Type.Shape}
    (d : Type.Domain) (row : Type.Domain.numericRow d = true)
    (baseTensor : Type.Shape.Index targetShape → Core.base.Refined d)
    (indices : Type.Shape.Index updateShape → Type.Shape.Index targetShape)
    (updates : Type.Shape.Index updateShape → Core.base.Refined d)
    (position : Type.Shape.Index targetShape) :
    base.scatterAddAt d row
        (fun index => ⟨(baseTensor index).val.denote, (baseTensor index).property⟩)
        indices
        (fun index => ⟨(updates index).val.denote, (updates index).property⟩) position =
      ⟨(Core.base.scatterAddAt d row baseTensor indices updates position).val.denote,
        (Core.base.scatterAddAt d row baseTensor indices updates position).property⟩ := by
  let exactZero : Core.base.Refined d :=
    ⟨Core.base.rat 0, Core.base.rat_mem (Type.Domain.numeric_zero row)⟩
  let terms : Type.Shape.Index updateShape → Core.base.Refined d :=
    fun updateIdx =>
      if Type.Shape.indexEqual targetShape (indices updateIdx) position then
        updates updateIdx
      else
        exactZero
  have reduced := realReduce_represents .sum d row terms rfl
  have eqTerms :
      (fun updateIdx =>
        if Type.Shape.indexEqual targetShape (indices updateIdx) position then
          (⟨(updates updateIdx).val.denote, (updates updateIdx).property⟩ : base.Refined d)
        else
          ⟨base.rat 0, base.rat_mem (Type.Domain.numeric_zero row)⟩) =
      (fun updateIdx => ⟨(terms updateIdx).val.denote, (terms updateIdx).property⟩) := by
    funext updateIdx
    dsimp only [terms]
    split
    · rfl
    · exact Subtype.ext rfl
  apply Subtype.ext
  change base.add (baseTensor position).val.denote
      (base.reduceAt .sum d row _).val =
    (Core.base.add (baseTensor position).val (Core.base.reduceAt .sum d row terms).val).denote
  rw [eqTerms]
  have deltaEq : (base.reduceAt .sum d row (fun k => ⟨(terms k).val.denote, (terms k).property⟩)).val =
      (Core.base.reduceAt .sum d row terms).val.denote :=
    congrArg Subtype.val reduced
  rw [deltaEq]
  exact (Term.denote_sum _ _).symm

@[trust_claim] theorem literal_represents :
    {place : Core.LiteralPlace} →
      {ty : Type.Ty} →
      (form : Core.LiteralForm place ty) →
      (value : form.Carrier) →
      (cert : Check.Certificate.Cert ty) →
      Represents ty (form.denote Core.base value) cert (form.denote base value)
  | _, _, .bool, _, _ | _, _, .nat, _, _ | _, _, .atom, _, _
  | _, _, .index _, _, _ => rfl
  | _, _, .real _, _, _ => Subtype.ext rfl
  | _, _, .product left right, value, cert =>
      ⟨literal_represents left value.1 cert.1, literal_represents right value.2 cert.2⟩
  | _, _, .tensor _ element, value, cert =>
      fun index => literal_represents element (value.apply index) (cert index)

private theorem checked_represents_self {extent : Nat}
    (value : (Core.Checked extent).denote Core.base)
    (cert : Check.Certificate.Cert (Core.Checked extent)) :
    Represents (Core.Checked extent) value cert value := by
  rcases value with (value | value) | value <;> exact rfl

def JudgmentRepresents {context : Core.Ctx} :
    (judgment : Core.Judgment) →
      Core.JDen Core.base context judgment →
      Check.JCheck context judgment →
      Core.Env Core.base context →
      Check.EnvCert context →
      Core.JDen base context judgment →
      Core.Env base context →
      Prop
  | .val ty, exact, checked, exactEnvironment, certs, real, realEnvironment =>
      ∀ cert,
        checked exactEnvironment certs = some cert →
          Represents ty (exact exactEnvironment) cert (real realEnvironment)
  | .args types, exact, checked, exactEnvironment, certs, real, realEnvironment =>
      ∀ cert,
        checked exactEnvironment certs = some cert →
          ArgsRepresents types (exact exactEnvironment) cert (real realEnvironment)
  | .code _ _, _, _, _, _, _, _ => True

@[trust_claim] theorem natFloor?_sound {term : Term} {n : Nat} (found : term.natFloor? = some n) :
    natFloor term.denote = n := by
  unfold Term.natFloor? Term.Expression.natFloor? at found
  split at found
  · rename_i value literal
    cases found
    show natFloor term.expression.denote = _
    rw [literal]
    exact natFloor_ofRat _
  · obtain ⟨interval, enclosed, decided⟩ := Option.bind_eq_some_iff.mp found
    split at decided
    · rename_i below
      cases decided
      have member := Term.Expression.enclose?_sound _ enclosed
      obtain ⟨_, lower⟩ := floor_bracket interval.lo
      refine (natFloor_eq_iff _ _).mpr
        ⟨Dedekind.lt_of_le_of_lt member.2 ((Dedekind.ofRat_lt_iff _ _).mpr below),
          fun m less fallen => ?_⟩
      exact Dedekind.not_le_of_lt fallen
        (Dedekind.le_trans ((Dedekind.ofRat_le_iff _ _).mpr (lower m less)) member.1)
    · cases decided

theorem classify_represents (d : Type.Domain) (value : Term)
    (cert : Check.Certificate.Cert (.sum .unit (.real d)))
    (decided : Check.classifyDecided d value = true) :
    Represents (.sum .unit (.real d)) (Core.classify d value) cert
      (classify d.Holds value.denote) := by
  cases d with
  | all =>
      rw [classify_of_holds (holds := Type.Domain.Holds .all) trivial]
      rfl
  | nonneg =>
      obtain ⟨_, decision⟩ := Option.isSome_iff_exists.mp decided
      rcases Term.NNTerm.classify_decided decision with
        ⟨inside, selected⟩ | ⟨selected, outside⟩
      · change Represents (.sum .unit (.real .nonneg)) (Term.NNTerm.classify value) cert _
        rw [selected, classify_of_holds (holds := Type.Domain.Holds .nonneg) inside]
        rfl
      · change Represents (.sum .unit (.real .nonneg)) (Term.NNTerm.classify value) cert _
        rw [selected, classify_of_not_holds (holds := Type.Domain.Holds .nonneg) outside]
        rfl
  | positive =>
      obtain ⟨answer, decision⟩ := Option.isSome_iff_exists.mp decided
      change Represents (.sum .unit (.real .positive)) (Term.PosTerm.guard value) cert _
      cases answer with
      | true =>
          obtain ⟨inside, selected⟩ := Term.PosTerm.guard_of_positive decision
          rw [selected, classify_of_holds (holds := Type.Domain.Holds .positive) inside]
          rfl
      | false =>
          obtain ⟨selected, outside⟩ := Term.PosTerm.guard_of_not_positive decision
          rw [selected, classify_of_not_holds (holds := Type.Domain.Holds .positive) outside]
          rfl
  | nonzero =>
      obtain ⟨aboveSome, belowSome⟩ := Bool.and_eq_true_iff.mp decided
      obtain ⟨_, above⟩ := Option.isSome_iff_exists.mp aboveSome
      obtain ⟨_, below⟩ := Option.isSome_iff_exists.mp belowSome
      change Represents (.sum .unit (.real .nonzero)) (Term.NonzeroTerm.classify value) cert _
      rcases Term.NonzeroTerm.classify_decided above below with
        ⟨inside, selected, same⟩ | ⟨selected, zero⟩
      · rw [selected,
          classify_of_holds (holds := Type.Domain.Holds .nonzero) (same ▸ inside.property)]
        cases inside
        cases same
        rfl
      · rw [selected,
          classify_of_not_holds (holds := Type.Domain.Holds .nonzero) fun outside => outside zero]
        rfl
  | aboveMinusOne =>
      obtain ⟨_, decision⟩ := Option.isSome_iff_exists.mp decided
      change Represents (.sum .unit (.real .aboveMinusOne)) (Term.AboveTerm.classify value) cert _
      rcases Term.AboveTerm.classify_decided decision with
        ⟨inside, selected⟩ | ⟨selected, outside⟩
      · rw [selected, classify_of_holds (holds := Type.Domain.Holds .aboveMinusOne) inside]
        rfl
      · rw [selected, classify_of_not_holds (holds := Type.Domain.Holds .aboveMinusOne) outside]
        rfl
  | unitInterval =>
      obtain ⟨lowerSome, upperSome⟩ := Bool.and_eq_true_iff.mp decided
      obtain ⟨lower, lowerFound⟩ := Option.isSome_iff_exists.mp lowerSome
      obtain ⟨upper, upperFound⟩ := Option.isSome_iff_exists.mp upperSome
      have lowerSound := Term.le?_sound lowerFound
      have upperSound := Term.le?_sound upperFound
      simp only [Term.denote_rat, Dedekind.ofRat_zero, Dedekind.ofRat_one] at lowerSound upperSound
      cases lower with
      | false =>
          have outside : ¬Type.Domain.Holds .unitInterval value.denote := fun inside =>
            Bool.false_ne_true (lowerSound.mpr inside.1)
          rw [classify_of_not_holds outside]
          simp [Core.classify, lowerFound, Represents]
      | true =>
          cases upper with
          | false =>
              have outside : ¬Type.Domain.Holds .unitInterval value.denote := fun inside =>
                Bool.false_ne_true (upperSound.mpr inside.2)
              rw [classify_of_not_holds outside]
              simp [Core.classify, lowerFound, upperFound, Represents]
          | true =>
              have inside : Type.Domain.Holds .unitInterval value.denote :=
                ⟨lowerSound.mp rfl, upperSound.mp rfl⟩
              rw [classify_of_holds inside]
              simp [Core.classify, lowerFound, upperFound, Represents]

@[trust_claim] theorem UnaryOp.represents {operand result : Type.Ty}
    (op : Core.UnaryOp operand result) {value : operand.denote Core.base}
    {realValue : operand.denote base} {operandCert : Check.Certificate.Cert operand}
    (cert : Check.Certificate.Cert result)
    (represented : Represents operand value operandCert realValue)
    (decided : Check.UnaryOp.decided op value = true) :
    Represents result (op.eval Core.base value) cert (op.eval base realValue) := by
  cases op
  case natToReal =>
    have equal : value = realValue := represented
    subst realValue
    exact Subtype.ext rfl
  all_goals have equal : realValue = _ := represented; subst equal
  case widen => exact Subtype.ext rfl
  case clamp => exact Subtype.ext (congrArg NNReal.toReal (Term.NNTerm.denote_clamp value.val)).symm
  case neg => exact Subtype.ext (Term.denote_negation value.val).symm
  case sqrt row =>
    exact Subtype.ext (Term.denote_root
      ⟨value.val, Type.Domain.sqrtRow_nonneg row value.property⟩).symm
  case exp => exact Subtype.ext (Term.denote_exponential value.val).symm
  case log => exact Subtype.ext (Term.denote_logarithm _).symm
  case lgamma => exact Subtype.ext rfl
  case sin => exact Subtype.ext rfl
  case cos => exact Subtype.ext rfl
  case atan => exact Subtype.ext rfl
  case normalCdf => exact Subtype.ext rfl
  case logNormalCdf => exact Subtype.ext rfl
  case tanh => exact Subtype.ext rfl
  case logistic => exact Subtype.ext rfl
  case log1p =>
    exact Subtype.ext ((Term.denote_logarithm _).trans
      (congrArg Probability.Analysis.Logarithm.logIntegral (Term.denote_sum (.rat 1) value.val))).symm
  case natFloor =>
    obtain ⟨n, found⟩ := Option.isSome_iff_exists.mp decided
    show Option.getD (Term.natFloor? value.val) 0 = natFloor value.val.denote
    rw [found, natFloor?_sound found]
    rfl
  case classify d => exact classify_represents d value.val cert decided

@[trust_claim] theorem BinaryOp.represents {left right result : Type.Ty}
    (op : Core.BinaryOp left right result) {leftValue : left.denote Core.base}
    {rightValue : right.denote Core.base} {leftReal : left.denote base}
    {rightReal : right.denote base} {leftCert : Check.Certificate.Cert left}
    {rightCert : Check.Certificate.Cert right} (cert : Check.Certificate.Cert result)
    (leftRepresented : Represents left leftValue leftCert leftReal)
    (rightRepresented : Represents right rightValue rightCert rightReal)
    (decided : Check.BinaryOp.decided op leftValue rightValue = true) :
    Represents result (op.eval Core.base leftValue rightValue) cert
      (op.eval base leftReal rightReal) := by
  cases op <;>
    try (have leftEqual : leftReal = _ := leftRepresented
         have rightEqual : rightReal = _ := rightRepresented
         subst leftEqual rightEqual)
  case lt d =>
    obtain ⟨answer, decision⟩ := Option.isSome_iff_exists.mp decided
    show (Term.lt? leftValue.val rightValue.val).getD false = _
    rw [decision]
    exact (realLt_decided decision).symm
  case add => exact Subtype.ext (Term.denote_sum leftValue.val rightValue.val).symm
  case mul => exact Subtype.ext (Term.denote_product leftValue.val rightValue.val).symm
  case sub => exact Subtype.ext (Term.denote_difference leftValue.val rightValue.val).symm
  case div row =>
    exact Subtype.ext (Term.denote_quotient leftValue.val
      ⟨rightValue.val, Type.Domain.divRow_nonzero row rightValue.property⟩).symm
  case natEq | natAdd | natSub | natMul | natDiv | natMod | natLt =>
    have leftEqual : _ = leftReal := leftRepresented
    have rightEqual : _ = rightReal := rightRepresented
    subst leftEqual rightEqual
    rfl

theorem positions_represents (shape : Type.Shape)
    (replacement : (sort ctor : Nat) →
      (RePPL.Ch.Syntax.List.Declaration.fields (.index shape)).cert sort ctor)
    (items : List (Type.Shape.Index shape)) :
    Represents (.list (.index shape)) (Core.encodeList Core.base (.index shape) items)
      (fun _ => replacement) (Core.encodeList base (.index shape) items) := by
  refine (Check.Certificate.Cert.treeRepresents_uniform_iff_lift _ _ _ _ _ _).mpr ?_
  induction items with
  | nil => exact .node _ rfl fun index => index.elim0
  | cons head tail induction =>
      refine .node _ rfl fun index => ?_
      rcases index with ⟨_ | index, bound⟩
      · exact induction
      · change index + 1 < 1 at bound
        omega

@[trust_claim] theorem eval_represents {context : Core.Ctx} {judgment : Core.Judgment}
    (phrase : Core.Phrase context judgment) (pure : Core.Pure phrase)
    (exact : Core.Env Core.base context) (certs : Check.EnvCert context)
    (real : Core.Env base context) (represented : EnvRepresents context exact certs real) :
    JudgmentRepresents judgment (phrase.eval Core.base pure) (Check.check phrase pure) exact certs
      (phrase.eval base pure) real := by
  induction phrase with
  | var boundVar =>
      intro cert found
      simp only [phrase_walk] at found
      cases found
      simp only [phrase_eval]
      exact lookup_represents boundVar exact certs real represented
  | unit => intro _ _; simp only [phrase_eval]; rfl
  | literal form value =>
      intro cert _
      simp only [phrase_eval]
      exact literal_represents form value cert
  | argsNil => intro _ _; trivial
  | ret
  | prim
  | lift
  | bind
  | score
  | sumCases
  | superpose
  | mem
  | memRec
  | vmap
  | force
  | promote
  | fail
  | fix
  | rankFix
  | foldM
  | normalizeTotal =>
      trivial
  | thunk => nomatch pure
  | nullary op =>
      cases op with
      | pi =>
          intro _ _
          simp only [phrase_eval] <;> exact rfl
      | positions shape =>
          intro cert found
          obtain rfl : Check.Certificate.Cert.default _ = cert := Option.some.inj found
          simp only [phrase_eval]
          exact positions_represents shape _ _
  | atomEq left right leftIH rightIH =>
      intro cert found
      simp only [phrase_walk] at found
      obtain ⟨leftCert, leftFound, found⟩ := bind_eq_some found
      obtain ⟨rightCert, rightFound, _⟩ := bind_eq_some found
      have leftEqual := leftIH (Core.Pure.left pure) exact certs real represented leftCert leftFound
      have rightEqual :=
        rightIH (Core.Pure.right pure) exact certs real represented rightCert rightFound
      simp only [Represents, phrase_eval] at leftEqual rightEqual ⊢
      rw [leftEqual, rightEqual]
  | indexEq left right leftIH rightIH =>
      intro cert found
      simp only [phrase_walk] at found
      obtain ⟨leftCert, leftFound, found⟩ := bind_eq_some found
      obtain ⟨rightCert, rightFound, _⟩ := bind_eq_some found
      have leftEqual := leftIH (Core.Pure.left pure) exact certs real represented leftCert leftFound
      have rightEqual :=
        rightIH (Core.Pure.right pure) exact certs real represented rightCert rightFound
      simp only [Represents, phrase_eval] at leftEqual rightEqual ⊢
      rw [leftEqual, rightEqual]
  | indexArith op left right leftIH rightIH =>
      intro cert found
      simp only [phrase_walk] at found
      obtain ⟨leftCert, leftFound, found⟩ := bind_eq_some found
      obtain ⟨rightCert, rightFound, _⟩ := bind_eq_some found
      have leftEqual := leftIH (Core.Pure.left pure) exact certs real represented leftCert leftFound
      have rightEqual :=
        rightIH (Core.Pure.right pure) exact certs real represented rightCert rightFound
      simp only [Represents, phrase_eval] at leftEqual rightEqual ⊢
      rw [leftEqual, rightEqual]
      exact checked_represents_self _ cert
  | pair left right leftIH rightIH =>
      intro cert found
      simp only [phrase_walk] at found
      obtain ⟨leftCert, leftFound, found⟩ := bind_eq_some found
      obtain ⟨rightCert, rightFound, found⟩ := bind_eq_some found
      cases found
      simp only [phrase_eval]
      exact ⟨leftIH (Core.Pure.left pure) exact certs real represented leftCert leftFound,
        rightIH (Core.Pure.right pure) exact certs real represented rightCert rightFound⟩
  | projectFirst child induction =>
      intro cert found
      simp only [phrase_walk] at found
      obtain ⟨childCert, childFound, equal⟩ := map_eq_some found
      subst equal
      simp only [phrase_eval]
      exact (induction (Core.Pure.right (Core.Pure.right pure)) exact certs real represented
        childCert childFound).1
  | projectSecond child induction =>
      intro cert found
      simp only [phrase_walk] at found
      obtain ⟨childCert, childFound, equal⟩ := map_eq_some found
      subst equal
      simp only [phrase_eval]
      exact (induction (Core.Pure.right (Core.Pure.right pure)) exact certs real represented
        childCert childFound).2
  | inl child induction =>
      intro cert found
      simp only [phrase_walk] at found
      obtain ⟨childCert, childFound, equal⟩ := map_eq_some found
      subst equal
      simp only [phrase_eval]
      exact induction (Core.Pure.right (Core.Pure.right pure)) exact certs real represented
        childCert childFound
  | inr child induction =>
      intro cert found
      simp only [phrase_walk] at found
      obtain ⟨childCert, childFound, equal⟩ := map_eq_some found
      subst equal
      simp only [phrase_eval]
      exact induction (Core.Pure.right (Core.Pure.right pure)) exact certs real represented
        childCert childFound
  | valueSumCases scrutinee left right scrutineeIH leftIH rightIH =>
      intro cert found
      simp only [phrase_walk] at found
      obtain ⟨scrutineeCert, scrutineeFound, found⟩ := bind_eq_some found
      have agreement :=
        scrutineeIH (Core.Pure.left pure) exact certs real represented scrutineeCert scrutineeFound
      simp only [phrase_eval]
      revert found agreement
      generalize scrutinee.eval Core.base (Core.Pure.left pure) exact = exactValue
      generalize scrutinee.eval base (Core.Pure.left pure) real = realValue
      intro found agreement
      cases exactValue with
      | inl exactValue =>
          cases realValue with
          | inl realValue =>
              exact leftIH (Core.Pure.left (Core.Pure.right pure)) (exactValue, exact)
                (scrutineeCert.1, certs) (realValue, real) ⟨agreement, represented⟩ cert found
          | inr _ => exact agreement.elim
      | inr exactValue =>
          cases realValue with
          | inl _ => exact agreement.elim
          | inr realValue =>
              exact rightIH (Core.Pure.right (Core.Pure.right pure)) (exactValue, exact)
                (scrutineeCert.2, certs) (realValue, real) ⟨agreement, represented⟩ cert found
  | lam body induction =>
      intro cert found
      simp only [phrase_walk] at found
      cases found
      intro exactArgument argumentCert realArgument argumentRepresented resultCert resultFound
      simp only [phrase_eval]
      exact induction (Core.Pure.right (Core.Pure.right pure)) (exactArgument, exact)
        (argumentCert, certs) (realArgument, real) ⟨argumentRepresented, represented⟩ resultCert
        resultFound
  | app function argument functionIH argumentIH =>
      intro cert found
      simp only [phrase_walk] at found
      obtain ⟨functionCert, functionFound, found⟩ := bind_eq_some found
      obtain ⟨argumentCert, argumentFound, found⟩ := bind_eq_some found
      simp only [phrase_eval]
      exact functionIH (Core.Pure.left pure) exact certs real represented functionCert functionFound
        _ argumentCert _
        (argumentIH (Core.Pure.right pure) exact certs real represented argumentCert argumentFound)
        cert found
  | ite condition left right conditionIH leftIH rightIH =>
      intro cert found
      simp only [phrase_walk] at found
      obtain ⟨conditionCert, conditionFound, found⟩ := bind_eq_some found
      have equal : condition.eval Core.base (Core.Pure.left pure) exact =
          condition.eval base (Core.Pure.left pure) real :=
        conditionIH (Core.Pure.left pure) exact certs real represented conditionCert conditionFound
      simp only [phrase_eval]
      rw [← equal]
      revert found
      cases condition.eval Core.base (Core.Pure.left pure) exact <;> intro found
      · exact rightIH (Core.Pure.right (Core.Pure.right pure)) exact certs real represented cert
          found
      · exact leftIH (Core.Pure.left (Core.Pure.right pure)) exact certs real represented cert found
  | binary op left right leftIH rightIH =>
      intro cert found
      simp only [phrase_walk] at found
      obtain ⟨leftCert, leftFound, found⟩ := bind_eq_some found
      obtain ⟨rightCert, rightFound, found⟩ := bind_eq_some found
      have decided : Check.BinaryOp.decided op (left.eval Core.base (Core.Pure.left pure) exact)
            (right.eval Core.base (Core.Pure.right pure) exact) = true := by
        revert found
        split
        · intro _; assumption
        · intro found; cases found
      simp only [phrase_eval]
      show Represents _
        (op.eval Core.base (left.eval Core.base (Core.Pure.left pure) exact)
          (right.eval Core.base (Core.Pure.right pure) exact))
        cert
        (op.eval base (left.eval base (Core.Pure.left pure) real)
          (right.eval base (Core.Pure.right pure) real))
      exact BinaryOp.represents op cert
        (leftIH (Core.Pure.left pure) exact certs real represented leftCert leftFound)
        (rightIH (Core.Pure.right pure) exact certs real represented rightCert rightFound) decided
  | unary op child childIH =>
      intro cert found
      simp only [phrase_walk] at found
      obtain ⟨childCert, childFound, found⟩ := bind_eq_some found
      have decided : Check.UnaryOp.decided op (child.eval Core.base pure exact) = true := by
        revert found
        split
        · intro _; assumption
        · intro found; cases found
      simp only [phrase_eval]
      show Represents _ (op.eval Core.base (child.eval Core.base pure exact)) cert
        (op.eval base (child.eval base pure real))
      exact UnaryOp.represents op cert
        (childIH pure exact certs real represented childCert childFound) decided
  | reduce op numeric tensor tensorIH =>
      intro cert found
      simp only [phrase_walk] at found
      obtain ⟨tensorCert, tensorFound, found⟩ := bind_eq_some found
      have entries := tensorIH pure exact certs real represented tensorCert tensorFound
      have decided : Check.reduceDecided op numeric (tensor.eval Core.base pure exact) = true := by
        revert found
        split
        · intro _; assumption
        · intro found; cases found
      simp only [phrase_eval]
      show Represents _ (Core.base.reduce op numeric (tensor.eval Core.base pure exact)) cert
        (base.reduce op numeric (tensor.eval base pure real))
      generalize tensor.eval Core.base pure exact = values at entries decided ⊢
      generalize tensor.eval base pure real = realValues at entries ⊢
      clear tensorIH tensorFound found
      cases numeric with
      | real d row =>
          have equal : realValues =
              fun index => ⟨(values index).val.denote, (values index).property⟩ :=
            funext fun index => entries index
          subst equal
          exact realReduce_represents op d row values decided
  | tabulate body induction =>
      intro cert found
      simp only [phrase_walk] at found
      revert found
      split
      · rename_i every
        intro found
        cases found
        intro index
        have listed := List.all_eq_true.mp every index (Type.Shape.mem_enumerate _ index)
        obtain ⟨indexCert, indexFound⟩ := Option.isSome_iff_exists.mp listed
        have indexRepresented := induction pure (index, exact) ((), certs) (index, real)
          ⟨rfl, represented⟩ indexCert indexFound
        simp only [phrase_eval]
        show Represents _ (body.eval Core.base pure (index, exact)) _
          (body.eval base pure (index, real))
        split
        · rw [indexFound]
          exact indexRepresented
        · rename_i plain
          exact represents_cert_irrelevant _ (Bool.eq_false_iff.mpr plain) _ _ _ _ indexRepresented
      · intro found
        cases found
  | tensorIndex tensor index tensorIH indexIH =>
      intro cert found
      simp only [phrase_walk] at found
      obtain ⟨tensorCert, tensorFound, found⟩ := bind_eq_some found
      obtain ⟨indexCert, indexFound, found⟩ := bind_eq_some found
      cases found
      have equal := indexIH (Core.Pure.right pure) exact certs real represented indexCert indexFound
      have entries :=
        tensorIH (Core.Pure.left pure) exact certs real represented tensorCert tensorFound
      simp only [Represents, phrase_eval] at equal ⊢
      rw [← equal]
      simpa only [Represents] using entries
        (Core.Phrase.eval Core.base index (Core.Pure.right pure) exact)
  | dotGeneral spec numeric valid lhs rhs lhsIH rhsIH =>
      intro cert found
      simp only [phrase_walk] at found
      obtain ⟨lhsCert, lhsFound, found⟩ := bind_eq_some found
      obtain ⟨rhsCert, rhsFound, found⟩ := bind_eq_some found
      cases found
      have lhsRep := lhsIH (Core.Pure.left pure) exact certs real represented lhsCert lhsFound
      have rhsRep := rhsIH (Core.Pure.right pure) exact certs real represented rhsCert rhsFound
      simp only [phrase_eval]
      cases numeric with
      | real d row =>
          intro outIdx
          have lhsEq : lhs.eval base (Core.Pure.left pure) real =
              fun index =>
                ⟨(lhs.eval Core.base (Core.Pure.left pure) exact index).val.denote,
                  (lhs.eval Core.base (Core.Pure.left pure) exact index).property⟩ :=
            funext fun index => lhsRep index
          have rhsEq : rhs.eval base (Core.Pure.right pure) real =
              fun index =>
                ⟨(rhs.eval Core.base (Core.Pure.right pure) exact index).val.denote,
                  (rhs.eval Core.base (Core.Pure.right pure) exact index).property⟩ :=
            funext fun index => rhsRep index
          change base.dotGeneralAt spec valid.down d row
              (lhs.eval base (Core.Pure.left pure) real)
              (rhs.eval base (Core.Pure.right pure) real) outIdx = _
          rw [lhsEq, rhsEq]
          exact realDotGeneral_represents spec valid.down d row _ _ outIdx
  | scatterAdd numeric baseTensor indices updates baseIH indicesIH updatesIH =>
      intro cert found
      simp only [phrase_walk] at found
      obtain ⟨baseCert, baseFound, found⟩ := bind_eq_some found
      obtain ⟨indicesCert, indicesFound, found⟩ := bind_eq_some found
      obtain ⟨updatesCert, updatesFound, found⟩ := bind_eq_some found
      cases found
      have baseRep := baseIH (Core.Pure.left pure) exact certs real represented baseCert baseFound
      have indicesRep :=
        indicesIH (Core.Pure.left (Core.Pure.right pure)) exact certs real represented
          indicesCert indicesFound
      have updatesRep :=
        updatesIH (Core.Pure.right (Core.Pure.right pure)) exact certs real represented
          updatesCert updatesFound
      simp only [phrase_eval]
      cases numeric with
      | real d row =>
          intro position
          have baseEq : baseTensor.eval base (Core.Pure.left pure) real =
              fun index =>
                ⟨(baseTensor.eval Core.base (Core.Pure.left pure) exact index).val.denote,
                  (baseTensor.eval Core.base (Core.Pure.left pure) exact index).property⟩ :=
            funext fun index => baseRep index
          have indicesEq : indices.eval base (Core.Pure.left (Core.Pure.right pure)) real =
              indices.eval Core.base (Core.Pure.left (Core.Pure.right pure)) exact :=
            funext fun index => (indicesRep index).symm
          have updatesEq : updates.eval base (Core.Pure.right (Core.Pure.right pure)) real =
              fun index =>
                ⟨(updates.eval Core.base (Core.Pure.right (Core.Pure.right pure)) exact index).val.denote,
                  (updates.eval Core.base (Core.Pure.right (Core.Pure.right pure)) exact index).property⟩ :=
            funext fun index => updatesRep index
          change base.scatterAddAt d row
              (baseTensor.eval base (Core.Pure.left pure) real)
              (indices.eval base (Core.Pure.left (Core.Pure.right pure)) real)
              (updates.eval base (Core.Pure.right (Core.Pure.right pure)) real) position = _
          rw [baseEq, indicesEq, updatesEq]
          exact realScatterAdd_represents d row _ _ _ position
  | roll child induction =>
      intro cert found
      simp only [phrase_walk] at found
      obtain ⟨childCert, childFound, found⟩ := bind_eq_some found
      cases found
      simp only [phrase_eval]
      exact Check.Certificate.Cert.roll_represents _ _ _ childCert _
        (induction (Core.Pure.right pure) exact certs real represented childCert childFound)
  | unroll child same induction =>
      rcases same with ⟨rfl⟩
      intro cert found
      simp only [phrase_walk] at found
      obtain ⟨childCert, childFound, found⟩ := bind_eq_some found
      cases found
      simp only [phrase_eval]
      exact Check.Certificate.Cert.unroll_represents _ _ _ childCert _
        (induction (Core.Pure.right pure) exact certs real represented childCert childFound)
  | fold algebra tree same algebraIH treeIH =>
      rcases same with ⟨rfl⟩
      intro cert found
      simp only [phrase_walk] at found
      obtain ⟨algebraCert, algebraFound, found⟩ := bind_eq_some found
      obtain ⟨treeCert, treeFound, found⟩ := bind_eq_some found
      obtain ⟨folded, foldFound, found⟩ := bind_eq_some found
      cases found
      simp only [phrase_eval]
      rw [← Check.Certificate.Cert.fold_value _ _ _ _ _ _ folded foldFound]
      exact Check.Certificate.Cert.fold_represents _ _ _ algebraCert _
        (algebraIH (Core.Pure.left (Core.Pure.right pure)) exact certs real represented algebraCert
          algebraFound)
        _ treeCert _
        (treeIH (Core.Pure.right (Core.Pure.right pure)) exact certs real represented treeCert
          treeFound)
        folded foldFound
  | argsCons first rest firstIH restIH =>
      intro cert found
      simp only [phrase_walk] at found
      obtain ⟨firstCert, firstFound, found⟩ := bind_eq_some found
      obtain ⟨restCert, restFound, found⟩ := bind_eq_some found
      cases found
      simp only [phrase_eval]
      exact ⟨firstIH (Core.Pure.left pure) exact certs real represented firstCert firstFound,
        restIH (Core.Pure.right pure) exact certs real represented restCert restFound⟩

end RePPL.Ch.Exact.Representation.Value
