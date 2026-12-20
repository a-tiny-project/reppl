module

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Inference.Weighted.Estimation.Relation
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# The estimator translation of Church phrases

`estimatorCode` turns a phrase, read under roles, into Church code that samples
it. Scalars, data and functions keep their constructors. A draw keeps its
primitive. An integral, a thunk of an s-finite law on `unit`, becomes a thunk
of a probability law on finite nonnegative reals whose mean is its mass:

- `force t` forces the estimator of `t`;
- `score w` returns `w`, the exact estimate;
- `bind p q` whose source is a lifted draw samples the draw and runs the
  estimator of `q` at the sample (SAMPLE);
- `bind p q` whose source is an integral runs both estimators, each once and
  independently, and multiplies their draws (PRODUCT).

At an integral bind the source's role is the strategy. A lifted draw has a
draw's role and an integral has the integral role, so the phrase fixes the
strategy. A shared draw under PRODUCT is code that no case emits.

The translation is partial. `Estimable roles role p` holds exactly when every
node is accepted at its role. These are refused: `recur`, which belongs to the
recursion extension; `normalize`, `superpose`, `mem`, `vmap` and code-level
`sumCases`; tensors and lists, a `foldM` over a list among them, including the categorical primitive, whose
weights are a tensor; and every type with no role, such as an ordinary thunk.
-/

namespace RePPL.Inference.Weighted.Estimation.Code

open RePPL.Ch

/-- Each type has at most one role. -/
@[trust_claim] theorem _root_.RePPL.Inference.Weighted.Estimation.Relation.Role.unique {ty : Syntax.Type.Ty}
    (role other : Relation.Role ty) : role = other := by
  induction role with
  | scalar scalar => cases other <;> first | rfl | cases scalar
  | integral =>
      cases other with
      | scalar scalar => cases scalar
      | integral => rfl
  | product _ _ left right =>
      cases other with
      | scalar scalar => cases scalar
      | product first second => rw [left first, right second]
  | sum _ _ left right =>
      cases other with
      | scalar scalar => cases scalar
      | sum first second => rw [left first, right second]
  | arrow _ _ argument result =>
      cases other with
      | scalar scalar => cases scalar
      | arrow first second => rw [argument first, result second]

/-- The role of a type, where it has one. -/
@[trust_claim] def _root_.RePPL.Inference.Weighted.Estimation.Relation.Role.of? :
    (ty : Syntax.Type.Ty) → Option (Relation.Role ty)
  | .unit => some (.scalar .unit)
  | .bool => some (.scalar .bool)
  | .atom => some (.scalar .atom)
  | .nat => some (.scalar .nat)
  | .real domain => some (.scalar (.real domain))
  | .index shape => some (.scalar (.index shape))
  | .product left right =>
      (Relation.Role.of? left).bind fun left =>
        (Relation.Role.of? right).map fun right => .product left right
  | .sum left right =>
      (Relation.Role.of? left).bind fun left =>
        (Relation.Role.of? right).map fun right => .sum left right
  | .arrow argument result =>
      (Relation.Role.of? argument).bind fun argument =>
        (Relation.Role.of? result).map fun result => .arrow argument result
  | .thunk .sfin .unit => some .integral
  | .tensor _ _ | .thunk _ _ | .data _ _ _ => none

/-- The role a context gives a variable. -/
@[trust_claim] def _root_.RePPL.Inference.Weighted.Estimation.Relation.Roles.get :
    {context : Syntax.Core.Ctx} →
      {ty : Syntax.Type.Ty} →
      Relation.Roles context →
      Syntax.Core.Var context ty →
      Relation.Role ty
  | _, _, .cons role _, .head => role
  | _, _, .cons _ roles, .tail boundVar => roles.get boundVar

@[trust_claim] def estimatorVar :
    {context : Syntax.Core.Ctx} →
      {ty : Syntax.Type.Ty} →
      (roles : Relation.Roles context) →
      (boundVar : Syntax.Core.Var context ty) →
      Syntax.Core.Var (Relation.estimatorContext roles)
        (Relation.estimatorType (roles.get boundVar))
  | _, _, .cons _ _, .head => .head
  | _, _, .cons _ roles, .tail boundVar => .tail (estimatorVar roles boundVar)

/-- A variable read at another role of its type, which is the same role. -/
@[trust_claim] def castVar {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    {role other : Relation.Role ty} (same : role = other)
    (boundVar : Syntax.Core.Var context (Relation.estimatorType role)) :
    Syntax.Core.Var context (Relation.estimatorType other) :=
  same ▸ boundVar

/-- `y ← (u ← ret (); body); x ← source; ret (y·x)`: both estimators run once,
independently, and their draws multiply. -/
@[trust_claim] def productCode {context : Syntax.Core.Ctx}
    (source : Syntax.Core.Phrase context (.code .prob (.real .nonneg)))
    (body : Syntax.Core.Phrase (.unit :: context) (.code .prob (.real .nonneg))) :
    Syntax.Core.Phrase context (.code .prob (.real .nonneg)) :=
  ch% do
    let estimate ← do
      let discarded := ()
      body
    let independent ← source
    return estimate * independent

/-- The estimator translation under roles, with the condition under which it
accepts the phrase. -/
@[trust_claim] def estimatorCode {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (roles : Relation.Roles context) (role : Relation.JRole judgment)
    (phrase : Syntax.Core.Phrase context judgment) :
    Meaning.Space.Values.Denotation
      (Syntax.Core.Phrase (Relation.estimatorContext roles) (Relation.estimatorJudgment role)) :=
  match phrase, role with
  | .var boundVar, .val role =>
      .total (.var (castVar (Relation.Role.unique _ role) (estimatorVar roles boundVar)))
  | .unit, .val (.scalar _) => .total .unit
  | .atomEq left right, .val (.scalar _) =>
      .map2 (estimatorCode roles (.val (.scalar .atom)) left)
        (estimatorCode roles (.val (.scalar .atom)) right) fun left right => .atomEq left right
  | .indexEq left right, .val (.scalar _) =>
      .map2 (estimatorCode roles (.val (.scalar (.index _))) left)
        (estimatorCode roles (.val (.scalar (.index _))) right) fun left right =>
          .indexEq left right
  | .indexArith op left right, .val (.sum (.sum (.scalar _) (.scalar _)) (.scalar _)) =>
      .map2 (estimatorCode roles (.val (.scalar (.index _))) left)
        (estimatorCode roles (.val (.scalar (.index _))) right) fun left right =>
          .indexArith op left right
  | .literal form value, .val (.scalar _) => .total (.literal form value)
  | .pair first second, .val (.product left right) =>
      .map2 (estimatorCode roles (.val left) first) (estimatorCode roles (.val right) second)
        fun first second => .pair first second
  | .projectFirst (right := right) child, .val left =>
      match Relation.Role.of? right with
      | some right => (estimatorCode roles (.val (.product left right)) child).map .projectFirst
      | none => .none
  | .projectSecond (left := left) child, .val right =>
      match Relation.Role.of? left with
      | some left => (estimatorCode roles (.val (.product left right)) child).map .projectSecond
      | none => .none
  | .inl child, .val (.sum left _) => (estimatorCode roles (.val left) child).map .inl
  | .inr child, .val (.sum _ right) => (estimatorCode roles (.val right) child).map .inr
  | .valueSumCases (left := left) (right := right) scrutinee first second, .val role =>
      match Relation.Role.of? left, Relation.Role.of? right with
      | some left, some right =>
          .map3 (estimatorCode roles (.val (.sum left right)) scrutinee)
            (estimatorCode (.cons left roles) (.val role) first)
            (estimatorCode (.cons right roles) (.val role) second) fun scrutinee first second =>
              .valueSumCases scrutinee first second
      | _, _ => .none
  | .lam body, .val (.arrow argument result) =>
      (estimatorCode (.cons argument roles) (.val result) body).map .lam
  | .app (argument := argument) function value, .val result =>
      match Relation.Role.of? argument with
      | some argument =>
          .map2 (estimatorCode roles (.val (.arrow argument result)) function)
            (estimatorCode roles (.val argument) value) fun function value => .app function value
      | none => .none
  | .ite condition left right, .val role =>
      .map3 (estimatorCode roles (.val (.scalar .bool)) condition)
        (estimatorCode roles (.val role) left) (estimatorCode roles (.val role) right)
        fun condition left right => .ite condition left right
  | .nullary op, .val (.scalar _) => .total (.nullary op)
  | .unary (argument := argument) op child, .val (.scalar _) =>
      match Relation.Role.of? argument with
      | some (.scalar scalar) => (estimatorCode roles (.val (.scalar scalar)) child).map (.unary op)
      | _ => .none
  | .binary (left := left) (right := right) op first second, .val (.scalar _) =>
      match Relation.Role.of? left, Relation.Role.of? right with
      | some (.scalar leftScalar), some (.scalar rightScalar) =>
          .map2 (estimatorCode roles (.val (.scalar leftScalar)) first)
            (estimatorCode roles (.val (.scalar rightScalar)) second) (.binary op)
      | _, _ => .none
  | .argsNil, .args .nil => .total .argsNil
  | .argsCons first others, .args (.cons role rest) =>
      .map2 (estimatorCode roles (.val role) first) (estimatorCode roles (.args rest) others)
        fun first others => .argsCons first others
  | .ret value, .draw _ role => (estimatorCode roles (.val role) value).map .ret
  | .prim .uniform arguments, .draw _ (.scalar _) =>
      (estimatorCode roles (.args .nil) arguments).map (.prim .uniform)
  | .lift body, .draw _ role => estimatorCode roles (.draw .prob role) body
  | .bind (first := first) (left := left) (right := right) source body, role =>
      match left, right, role, first, source with
      | .prob, .prob, .draw _ role, first, source =>
          match Relation.Role.of? first with
          | some bound =>
              .map2 (estimatorCode roles (.draw .prob bound) source)
                (estimatorCode (.cons bound roles) (.draw .prob role) body) .bind
          | none => .none
      | .prob, .sfin, .integral, first, source =>
          match Relation.Role.of? first with
          | some bound =>
              .map2 (estimatorCode roles (.draw .prob bound) source)
                (estimatorCode (.cons bound roles) .integral body) .bind
          | none => .none
      | .sfin, .sfin, .integral, first, .lift source =>
          match Relation.Role.of? first with
          | some bound =>
              .map2 (estimatorCode roles (.draw .prob bound) source)
                (estimatorCode (.cons bound roles) .integral body) .bind
          | none => .none
      | .sfin, .sfin, .integral, .unit, source =>
          .map2 (estimatorCode roles .integral source)
            (estimatorCode (.cons (.scalar .unit) roles) .integral body) productCode
      | _, _, _, _, _ => .none
  | .score weight, .integral =>
      (estimatorCode roles (.val (.scalar (.real .nonneg))) weight).map .ret
  | .thunk body, .val .integral => (estimatorCode roles .integral body).map .thunk
  | .force child, .integral => (estimatorCode roles (.val .integral) child).map .force
  | _, _ => .none
termination_by structural phrase

/-- Every node of the phrase is accepted at its role. -/
abbrev Estimable {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (roles : Relation.Roles context) (role : Relation.JRole judgment)
    (phrase : Syntax.Core.Phrase context judgment) : Prop :=
  (estimatorCode roles role phrase).Dom

/-- The estimator code of an accepted phrase. -/
@[trust_claim] def estimate {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (roles : Relation.Roles context) (role : Relation.JRole judgment)
    (phrase : Syntax.Core.Phrase context judgment) (estimable : Estimable roles role phrase) :
    Syntax.Core.Phrase (Relation.estimatorContext roles) (Relation.estimatorJudgment role) :=
  (estimatorCode roles role phrase).get estimable

end RePPL.Inference.Weighted.Estimation.Code
