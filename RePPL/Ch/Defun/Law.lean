module

public import RePPL.Ch.Defun.Semantics
public import RePPL.Ch.Meaning.Simulate.Deterministic
public import RePPL.Ch.Meaning.Simulate.Deterministic.StateFix
public import RePPL.Ch.Meaning.Fix.StateLoop.Reflect
public import Probability.QuasiBorel.Measurable.Sum
public import RePPL.Ch.Meaning.Rewrite
public import RePPL.Ch.Meaning.Safe.Normalize
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# The law of defunctionalization

A derivation of `Translates` certifies the square (`Records.Square`) on every
pair of regions: one of source environments, and one of translated
environments whose realizations lie in the first. Wherever the source phrase
is safe on the first region, the translated phrase is safe on the second, and
at each of its environments the translated meaning, realized, is the source's
meaning at the realized environment. Each rule keeps the square, so every
derivation does (`Records.square`). A case split, a conditional, a binder and a
bind read their children on smaller regions, and the square holds there because
it holds on every pair.

At a program's boundary nothing is realized: the program context and the
result hold no closure type, so realization is a cast there. The translated
program, read at the source's context and type, is therefore safe on every
region where the source is, with the source's law (`lawRefines`).
-/

namespace RePPL.Ch.Defun.Law

open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Rewrite RePPL.Ch.Meaning.Space.Data RePPL.Ch.Meaning.Safe.Region RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning RePPL.Ch.Meaning.Space.Operations RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Space.Primitive RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Tensor RePPL.Ch.Meaning.Space RePPL.Ch.Meaning.Safe.Substitution RePPL.Ch.Meaning.Space.Types

/-! ### Casts and substitutions -/

/-- An environment read at an equal context. -/
noncomputable def castEnv :
    {context other : Syntax.Core.Ctx} →
      context = other →
      (environment context).Carrier →
      (environment other).Carrier
  | _, _, rfl, input => input

@[simp] theorem castEnv_apply_symm {context other : Syntax.Core.Ctx} (same : context = other)
    (input : (environment other).Carrier) : castEnv same (castEnv same.symm input) = input := by
  subst same
  rfl

theorem castEnv_cons {ty other : Syntax.Type.Ty} {context context' : Syntax.Core.Ctx}
    (head : ty = other) (tail : context = context') (same : ty :: context = other :: context')
    (input : (environment (ty :: context)).Carrier) :
    castEnv same input =
      (Realize.castHom head (Prod.fst input), castEnv tail (Prod.snd input)) := by
  subst head
  subst tail
  rfl

/-- A code phrase read at an equal context and an equal result type. -/
def castCode {grade : Syntax.Type.Grade} {context other : Syntax.Core.Ctx} {ty ty' : Syntax.Type.Ty}
    (sameContext : context = other) (sameTy : ty = ty') (code : Syntax.Core.Code context grade ty) :
    Syntax.Core.Code other grade ty' :=
  Translate.castPhrase sameContext (congrArg (Syntax.Core.Judgment.code grade) sameTy) code

/-- A cast code phrase is safe on a region wherever the code is safe on the
region read back along the cast. -/
theorem castCode_safe {grade : Syntax.Type.Grade} {context other : Syntax.Core.Ctx}
    {ty ty' : Syntax.Type.Ty} (sameContext : context = other) (sameTy : ty = ty')
    {code : Syntax.Core.Code context grade ty} {region : Region other}
    (safe : Safe code fun input => region (castEnv sameContext input)) :
    Safe (castCode sameContext sameTy code) region := by
  subst sameContext
  subst sameTy
  exact safe

/-- A cast code phrase means the code's law at the environment read back along
the cast, pushed along the cast of its result. -/
theorem meaningOn_castCode {grade : Syntax.Type.Grade} {context other : Syntax.Core.Ctx}
    {ty ty' : Syntax.Type.Ty} (sameContext : context = other) (sameTy : ty = ty')
    (code : Syntax.Core.Code context grade ty) {region : Region other}
    (safe : Safe code fun input => region (castEnv sameContext input))
    (cast : Safe (castCode sameContext sameTy code) region) (point : region.space.Carrier) :
    meaningOn (castCode sameContext sameTy code) region cast point =
      Laws.map grade (Realize.castHom sameTy)
        (meaningOn code (fun input => region (castEnv sameContext input)) safe
          ⟨castEnv sameContext.symm point.val,
            (congrArg region (castEnv_apply_symm sameContext point.val)).mpr point.property⟩) := by
  subst sameContext
  subst sameTy
  exact (Semantics.laws_map_id grade _ _).symm

/-- A cast value is safe on a region wherever the value is safe on the region
read back along the cast. -/
theorem safe_castPhrase {context other : Syntax.Core.Ctx} {ty ty' : Syntax.Type.Ty}
    (sameContext : context = other) (sameTy : ty = ty') {value : Syntax.Core.Val context ty}
    {region : Region other} (safe : Safe value fun input => region (castEnv sameContext input)) :
    Safe (Translate.castPhrase sameContext (congrArg Syntax.Core.Judgment.val sameTy) value)
      region := by
  subst sameContext
  subst sameTy
  exact safe

/-- A cast value means the value at the environment read back along the cast,
cast along the type's equation. -/
theorem meaningOn_castPhrase {context other : Syntax.Core.Ctx} {ty ty' : Syntax.Type.Ty}
    (sameContext : context = other) (sameTy : ty = ty') (value : Syntax.Core.Val context ty)
    {region : Region other} (safe : Safe value fun input => region (castEnv sameContext input))
    (cast : Safe (Translate.castPhrase sameContext (congrArg Syntax.Core.Judgment.val sameTy) value)
      region)
    (point : region.space.Carrier) :
    meaningOn (Translate.castPhrase sameContext (congrArg Syntax.Core.Judgment.val sameTy) value)
        region cast point =
      Realize.castHom sameTy
        (meaningOn value (fun input => region (castEnv sameContext input)) safe
          ⟨castEnv sameContext.symm point.val,
            (congrArg region (castEnv_apply_symm sameContext point.val)).mpr point.property⟩) := by
  subst sameContext
  subst sameTy
  rfl

/-- A code phrase cast along equations whose sides agree is itself. -/
theorem castCode_self {grade : Syntax.Type.Grade} {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (sameContext : context = context) (sameTy : ty = ty)
    (code : Syntax.Core.Code context grade ty) : castCode sameContext sameTy code = code :=
  rfl

/-- A substitution that puts a value for the newest variable is safe where the
value and the rest of the substitution are. -/
theorem consSubst_safe {source context : Syntax.Core.Ctx} {bound : Syntax.Type.Ty}
    {head : Syntax.Core.Val context bound} {tail : Syntax.Binding.Substitution source context}
    {region : Region context} (headSafe : Safe head region)
    (tailSafe : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
      Safe (tail boundVar) region) :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (bound :: source) ty),
      Safe (Translate.consSubst head tail boundVar) region
  | _, .head => headSafe
  | _, .tail boundVar => tailSafe boundVar

theorem betaStep_lawRefines {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    {source target : Syntax.Core.Phrase context judgment} (step : Translate.BetaStep source target) :
    LawRefines source target := by
  induction step with
  | head body value => exact beta_lawRefines body value
  | @function argument result source target value _ refines =>
      intro region safe
      obtain ⟨functionSafe, same⟩ := refines region safe.app_function
      refine ⟨Safe.app functionSafe safe.app_argument, Hom.ext fun point => ?_⟩
      rw [appOn_apply target value (Safe.app functionSafe safe.app_argument) functionSafe safe.app_argument point,
        appOn_apply source value safe safe.app_function safe.app_argument point, same]

namespace Records

variable {Γ : Syntax.Core.Ctx} (records : Records) (sites : Translate.Sites Γ records)

/-! ### Realization at ground types -/

theorem _root_.RePPL.Ch.Defun.Records.realize_unit_hom (globals : (environment Γ).Carrier) :
    records.realize sites globals .unit = Hom.identity _ :=
  Hom.ext fun value => records.realize_unit sites globals value

theorem _root_.RePPL.Ch.Defun.Records.realize_real_hom (globals : (environment Γ).Carrier)
    (domain : Syntax.Type.Domain) : records.realize sites globals (.real domain) = Hom.identity _ :=
  Hom.ext fun value => records.realize_real sites globals value

/-- At a type with no closure type, realization is the cast along the type's
translation. -/
theorem _root_.RePPL.Ch.Defun.Records.realize_closureFree_apply (globals : (environment Γ).Carrier)
    (ty : Syntax.Type.Ty) (free : Records.closureFree ty = true)
    (value : (Types.space (records.ty ty)).Carrier) :
    records.realize sites globals ty value =
      Realize.castHom (Records.translate_of_closureFree records.record free) value := by
  rw [records.realize_of_closureFree sites globals ty free, records.realizeFree_eq_castHom]

/-! ### The square -/

/-- The square of a translation on regions: for every region of source
environments and every region of translated environments whose realizations lie
in it, wherever the source phrase is safe on the first region, the translated
phrase is safe on the second, and at each of its environments the translated
meaning, realized, is the source's meaning at the realized environment. -/
@[trust_claim] def _root_.RePPL.Ch.Defun.Records.Square {Δ : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (source : Syntax.Core.Phrase (Δ ++ Γ) judgment)
    (target : Syntax.Core.Phrase (records.ctx (Δ ++ Γ)) (records.judgment judgment)) : Prop :=
  ∀ (region : Region (Δ ++ Γ)) (region' : Region (records.ctx (Δ ++ Γ)))
    (included : ∀ input, region' input → region (records.realizeEnv sites Δ input))
    (safe : Safe source region),
    ∃ translated : Safe target region',
      ∀ point : region'.space.Carrier,
        records.realizeJudgment sites (records.globalsOf sites Δ point.val) judgment
            (meaningOn target region' translated point) =
          meaningOn source region safe
            ⟨records.realizeEnv sites Δ point.val, included _ point.property⟩

def _root_.RePPL.Ch.Defun.Records.CodeSquare {Δ : Syntax.Core.Ctx}
    {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (source : Syntax.Core.Code (Δ ++ Γ) grade result)
    (target : Syntax.Core.Code (records.ctx (Δ ++ Γ)) grade (records.ty result)) : Prop :=
  ∀ (region : Region (Δ ++ Γ)) (region' : Region (records.ctx (Δ ++ Γ)))
    (included : ∀ input, region' input → region (records.realizeEnv sites Δ input))
    (safe : Safe source region),
    ∃ translated : Safe target region',
      ∀ point : region'.space.Carrier,
        Simulate.Deterministic.Square
          (records.realize sites (records.globalsOf sites Δ point.val) result)
          (Laws.embed grade (Types.space result) (meaningOn source region safe
            ⟨records.realizeEnv sites Δ point.val, included _ point.property⟩))
          (Laws.embed grade (Types.space (records.ty result)) (meaningOn target region' translated point))

theorem _root_.RePPL.Ch.Defun.Records.codeSquare_iff {Δ : Syntax.Core.Ctx}
    {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    {source : Syntax.Core.Code (Δ ++ Γ) grade result}
    {target : Syntax.Core.Code (records.ctx (Δ ++ Γ)) grade (records.ty result)} :
    records.CodeSquare sites source target ↔ records.Square sites source target := by
  constructor
  · intro square region region' included safe
    obtain ⟨translated, agrees⟩ := square region region' included safe
    refine ⟨translated, fun point => ?_⟩
    apply Laws.embed_injective grade (Types.space result)
    exact (Laws.embed_map grade _ _).trans (Simulate.Deterministic.map_of (agrees point))
  · intro square region region' included safe
    obtain ⟨translated, agrees⟩ := square region region' included safe
    refine ⟨translated, fun point => Simulate.Deterministic.of_map ?_⟩
    have agree : Laws.map grade
        (records.realize sites (records.globalsOf sites Δ point.val) result)
        (meaningOn target region' translated point) =
        meaningOn source region safe ⟨records.realizeEnv sites Δ point.val, included _ point.property⟩ :=
      agrees point
    exact (Laws.embed_map grade _ _).symm.trans
      (congrArg (Laws.embed grade (Types.space result)) agree)

/-! ### Variables and constants -/

theorem _root_.RePPL.Ch.Defun.Records.square_var {Δ : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (boundVar : Syntax.Core.Var (Δ ++ Γ) ty) :
    records.Square sites (.var boundVar) (.var (records.var boundVar)) :=
  fun _ _ included _ =>
    ⟨Safe.var _,
      fun point =>
        (congrArg _ (varOn_apply _ _ point)).trans
          ((records.lookup_realizeLocals sites (records.globalsOf sites Δ point.val) Δ boundVar
              point.val).symm.trans
            (varOn_apply _ _ ⟨_, included _ point.property⟩).symm)⟩

theorem _root_.RePPL.Ch.Defun.Records.square_unit {Δ : Syntax.Core.Ctx} :
    records.Square sites (Δ := Δ) .unit .unit :=
  fun _ _ _ _ =>
    ⟨Safe.unit,
      fun _ =>
        (records.realize_unit sites _ _).trans ((unitOn_apply _ _).trans (unitOn_apply _ _).symm)⟩

theorem _root_.RePPL.Ch.Defun.Records.square_literal {Δ : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (form : Syntax.Core.LiteralForm .top ty) (value : form.Carrier) :
    records.Square sites (Δ := Δ) (.literal form value) (records.literalCode form value) := by
  intro _ region' included _
  have literal : Safe (Syntax.Core.Val.literal (context := records.ctx (Δ ++ Γ)) form value)
      region' := Safe.literal _ _
  have same :=
    (Records.translate_of_closureFree records.record (Translate.LiteralForm.closureFree form)).symm
  refine ⟨Semantics.safe_castVal same literal, fun point => ?_⟩
  refine (congrArg (records.realize sites (records.globalsOf sites Δ point.val) ty)
      (Semantics.meaningOn_castVal same _ literal (Semantics.safe_castVal same literal)
        point)).trans
    ?_
  exact (records.realize_closureFree_apply sites _ ty (Translate.LiteralForm.closureFree form)
      _).trans
    ((Semantics.castHom_apply_symm _ _).trans ((literalOn_apply form value literal point).trans
      (literalOn_apply form value _ ⟨_, included _ point.property⟩).symm))

theorem castHom_self {ty : Syntax.Type.Ty} (same : ty = ty) (value : (Types.space ty).Carrier) :
    Realize.castHom same value = value := by
  cases same
  rfl

theorem _root_.RePPL.Ch.Defun.Records.square_nullary {Δ : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    (op : Syntax.Core.NullaryOp result) :
    records.Square sites (Δ := Δ) (.nullary op) (records.nullaryCode op) := by
  cases op with
  | pi =>
      exact fun _ _ _ _ =>
        ⟨Safe.nullary _,
          fun _ =>
            (records.realize_real sites _ _).trans
              ((nullaryOn_apply _ _ _).trans (nullaryOn_apply _ _ _).symm)⟩
  | positions shape =>
      exact fun _ _ _ _ =>
        ⟨Safe.nullary _,
          fun _ =>
            (records.realize_closureFree_apply sites _ _ (by rfl) _).trans
              ((castHom_self _ _).trans
                ((nullaryOn_apply _ _ _).trans (nullaryOn_apply _ _ _).symm))⟩

/-! ### Scalar operations -/

theorem _root_.RePPL.Ch.Defun.Records.square_atomEq {Δ : Syntax.Core.Ctx}
    {left right : Syntax.Core.Val (Δ ++ Γ) .atom} {left' right'}
    (leftSquare : records.Square sites left left')
    (rightSquare : records.Square sites right right') :
    records.Square sites (.atomEq left right) (.atomEq left' right') := by
  intro region region' included safe
  obtain ⟨leftSafe', leftAt⟩ := leftSquare region region' included safe.atomEq_left
  obtain ⟨rightSafe', rightAt⟩ := rightSquare region region' included safe.atomEq_right
  refine ⟨Safe.atomEq leftSafe' rightSafe', fun point => ?_⟩
  have leftEq : meaningOn left' region' leftSafe' point =
      meaningOn left region safe.atomEq_left ⟨_, included _ point.property⟩ :=
    (records.realize_atom sites _ _).symm.trans (leftAt point)
  have rightEq : meaningOn right' region' rightSafe' point =
      meaningOn right region safe.atomEq_right ⟨_, included _ point.property⟩ :=
    (records.realize_atom sites _ _).symm.trans (rightAt point)
  show records.realize sites (records.globalsOf sites Δ point.val) .bool
      (meaningOn (Syntax.Core.Phrase.atomEq left' right') region' _ point) = _
  refine Eq.trans ?_ (atomEqOn_apply left right safe safe.atomEq_left safe.atomEq_right _).symm
  rw [atomEqOn_apply left' right' _ leftSafe' rightSafe', Records.realize_bool, leftEq, rightEq]

theorem _root_.RePPL.Ch.Defun.Records.square_indexEq {Δ : Syntax.Core.Ctx}
    {shape : Syntax.Type.Shape} {left right : Syntax.Core.Val (Δ ++ Γ) (.index shape)}
    {left' right'} (leftSquare : records.Square sites left left')
    (rightSquare : records.Square sites right right') :
    records.Square sites (.indexEq left right) (.indexEq left' right') := by
  intro region region' included safe
  obtain ⟨leftSafe', leftAt⟩ := leftSquare region region' included safe.indexEq_left
  obtain ⟨rightSafe', rightAt⟩ := rightSquare region region' included safe.indexEq_right
  refine ⟨Safe.indexEq leftSafe' rightSafe', fun point => ?_⟩
  have leftEq : meaningOn left' region' leftSafe' point =
      meaningOn left region safe.indexEq_left ⟨_, included _ point.property⟩ :=
    (records.realize_index sites _ _).symm.trans (leftAt point)
  have rightEq : meaningOn right' region' rightSafe' point =
      meaningOn right region safe.indexEq_right ⟨_, included _ point.property⟩ :=
    (records.realize_index sites _ _).symm.trans (rightAt point)
  show records.realize sites (records.globalsOf sites Δ point.val) .bool
      (meaningOn (Syntax.Core.Phrase.indexEq left' right') region' _ point) = _
  refine Eq.trans ?_ (indexEqOn_apply left right safe safe.indexEq_left safe.indexEq_right _).symm
  rw [indexEqOn_apply left' right' _ leftSafe' rightSafe', Records.realize_bool, leftEq, rightEq]

theorem _root_.RePPL.Ch.Defun.Records.square_indexArith {Δ : Syntax.Core.Ctx} {n m : Nat}
    (op : Syntax.Core.IndexArith) {left : Syntax.Core.Val (Δ ++ Γ) (.index [n])}
    {right : Syntax.Core.Val (Δ ++ Γ) (.index [m])} {left' right'}
    (leftSquare : records.Square sites left left')
    (rightSquare : records.Square sites right right') :
    records.Square sites (.indexArith op left right) (.indexArith op left' right') := by
  intro region region' included safe
  obtain ⟨leftSafe', leftAt⟩ := leftSquare region region' included safe.indexArith_left
  obtain ⟨rightSafe', rightAt⟩ := rightSquare region region' included safe.indexArith_right
  refine ⟨Safe.indexArith op leftSafe' rightSafe', fun point => ?_⟩
  have leftEq : meaningOn left' region' leftSafe' point =
      meaningOn left region safe.indexArith_left ⟨_, included _ point.property⟩ :=
    (records.realize_index sites _ _).symm.trans (leftAt point)
  have rightEq : meaningOn right' region' rightSafe' point =
      meaningOn right region safe.indexArith_right ⟨_, included _ point.property⟩ :=
    (records.realize_index sites _ _).symm.trans (rightAt point)
  show records.realize sites (records.globalsOf sites Δ point.val) (Syntax.Core.Checked n)
      (meaningOn (Syntax.Core.Phrase.indexArith op left' right') region' _ point) = _
  refine Eq.trans ?_
    (indexArithOn_apply op left right safe safe.indexArith_left safe.indexArith_right _).symm
  rw [indexArithOn_apply op left' right' _ leftSafe' rightSafe',
    records.realize_closureFree_apply sites _ (Syntax.Core.Checked n) rfl, leftEq, rightEq]
  rfl

theorem _root_.RePPL.Ch.Defun.Records.square_unary {Δ : Syntax.Core.Ctx}
    {operand result : Syntax.Type.Ty} (op : Syntax.Core.UnaryOp operand result)
    {child : Syntax.Core.Val (Δ ++ Γ) operand} {child'}
    (childSquare : records.Square sites child child') :
    records.Square sites (.unary op child) (records.unaryCode op child') := by
  intro region region' included safe
  obtain ⟨childSafe', childAt⟩ := childSquare region region' included safe.unary_operand
  have operandFree : Records.closureFree operand = true := by cases op <;> rfl
  have resultFree : Records.closureFree result = true := by cases op <;> rfl
  have translated : Safe (records.unaryCode op child') region' := by
    cases op <;> exact Safe.unary _ childSafe'
  have unfolded : ∀ point,
      meaningOn (records.unaryCode op child') region' translated point =
        Realize.castHom (Records.translate_of_closureFree records.record resultFree).symm
          (unaryValue op
            (Realize.castHom (Records.translate_of_closureFree records.record operandFree)
              (meaningOn child' region' childSafe' point))) := by
    intro point
    cases op <;> exact (unaryOn_apply _ _ _ childSafe' point).trans rfl
  refine ⟨translated, fun point => ?_⟩
  have childEq : Realize.castHom (Records.translate_of_closureFree records.record operandFree)
        (meaningOn child' region' childSafe' point) =
      meaningOn child region safe.unary_operand ⟨_, included _ point.property⟩ :=
    (records.realize_closureFree_apply sites _ operand operandFree _).symm.trans (childAt point)
  show records.realize sites (records.globalsOf sites Δ point.val) result
      (meaningOn (records.unaryCode op child') region' translated point) =
    meaningOn (Syntax.Core.Phrase.unary op child) region safe ⟨_, included _ point.property⟩
  refine Eq.trans ?_ (unaryOn_apply op child safe safe.unary_operand _).symm
  rw [unfolded, records.realize_closureFree_apply sites _ result resultFree,
    Semantics.castHom_apply_symm, childEq]

theorem _root_.RePPL.Ch.Defun.Records.square_binary {Δ : Syntax.Core.Ctx}
    {left right result : Syntax.Type.Ty} (op : Syntax.Core.BinaryOp left right result)
    {first : Syntax.Core.Val (Δ ++ Γ) left} {second : Syntax.Core.Val (Δ ++ Γ) right}
    {first' second'} (firstSquare : records.Square sites first first')
    (secondSquare : records.Square sites second second') :
    records.Square sites (.binary op first second) (records.binaryCode op first' second') := by
  intro region region' included safe
  obtain ⟨firstSafe', firstAt⟩ := firstSquare region region' included safe.binary_left
  obtain ⟨secondSafe', secondAt⟩ := secondSquare region region' included safe.binary_right
  have leftFree : Records.closureFree left = true := by cases op <;> rfl
  have rightFree : Records.closureFree right = true := by cases op <;> rfl
  have resultFree : Records.closureFree result = true := by cases op <;> rfl
  have translated : Safe (records.binaryCode op first' second') region' := by
    cases op <;> exact Safe.binary _ firstSafe' secondSafe'
  have unfolded : ∀ point,
      meaningOn (records.binaryCode op first' second') region' translated point =
        Realize.castHom (Records.translate_of_closureFree records.record resultFree).symm
          (binaryValue op
            (Realize.castHom (Records.translate_of_closureFree records.record leftFree)
                (meaningOn first' region' firstSafe' point),
              Realize.castHom (Records.translate_of_closureFree records.record rightFree)
                (meaningOn second' region' secondSafe' point))) := by
    intro point
    cases op <;> exact (binaryOn_apply _ _ _ _ firstSafe' secondSafe' point).trans rfl
  refine ⟨translated, fun point => ?_⟩
  have firstEq : Realize.castHom (Records.translate_of_closureFree records.record leftFree)
        (meaningOn first' region' firstSafe' point) =
      meaningOn first region safe.binary_left ⟨_, included _ point.property⟩ :=
    (records.realize_closureFree_apply sites _ left leftFree _).symm.trans (firstAt point)
  have secondEq : Realize.castHom (Records.translate_of_closureFree records.record rightFree)
        (meaningOn second' region' secondSafe' point) =
      meaningOn second region safe.binary_right ⟨_, included _ point.property⟩ :=
    (records.realize_closureFree_apply sites _ right rightFree _).symm.trans (secondAt point)
  show records.realize sites (records.globalsOf sites Δ point.val) result
      (meaningOn (records.binaryCode op first' second') region' translated point) =
    meaningOn (Syntax.Core.Phrase.binary op first second) region safe ⟨_, included _ point.property⟩
  refine Eq.trans ?_ (binaryOn_apply op first second safe safe.binary_left safe.binary_right _).symm
  rw [unfolded, records.realize_closureFree_apply sites _ result resultFree,
    Semantics.castHom_apply_symm, firstEq, secondEq]

theorem _root_.RePPL.Ch.Defun.Records.square_reduce {Δ : Syntax.Core.Ctx}
    {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty} (op : Syntax.Core.Reduction)
    (numeric : Syntax.Core.Numeric element)
    {child : Syntax.Core.Val (Δ ++ Γ) (.tensor shape element)} {child'}
    (childSquare : records.Square sites child child') :
    records.Square sites (.reduce op numeric child) (records.reduceCode op numeric child') := by
  intro region region' included safe
  obtain ⟨childSafe', childAt⟩ := childSquare region region' included safe.reduce_child
  have elementFree : Records.closureFree element = true := by cases numeric <;> rfl
  have translated : Safe (records.reduceCode op numeric child') region' := by
    cases numeric <;> exact Safe.reduce _ _ childSafe'
  have unfolded : ∀ point,
      meaningOn (records.reduceCode op numeric child') region' translated point =
        Realize.castHom (Records.translate_of_closureFree records.record elementFree).symm
          (Operations.reduce shape op numeric
            (Realize.castHom
              (Records.translate_of_closureFree records.record (ty := .tensor shape element)
                elementFree)
              (meaningOn child' region' childSafe' point))) := by
    intro point
    cases numeric <;> exact (reduceOn_apply _ _ _ _ childSafe' point).trans rfl
  refine ⟨translated, fun point => ?_⟩
  have childEq : Realize.castHom
        (Records.translate_of_closureFree records.record (ty := .tensor shape element) elementFree)
        (meaningOn child' region' childSafe' point) =
      meaningOn child region safe.reduce_child ⟨_, included _ point.property⟩ :=
    (records.realize_closureFree_apply sites _ (.tensor shape element) elementFree _).symm.trans
      (childAt point)
  show records.realize sites (records.globalsOf sites Δ point.val) element
      (meaningOn (records.reduceCode op numeric child') region' translated point) =
    meaningOn (Syntax.Core.Phrase.reduce op numeric child) region safe
      ⟨_, included _ point.property⟩
  refine Eq.trans ?_ (reduceOn_apply op numeric child safe safe.reduce_child _).symm
  rw [unfolded, records.realize_closureFree_apply sites _ element elementFree,
    Semantics.castHom_apply_symm, childEq]

/-! ### Products, sums and selections -/

theorem _root_.RePPL.Ch.Defun.Records.square_pair {Δ : Syntax.Core.Ctx}
    {left right : Syntax.Type.Ty} {first : Syntax.Core.Val (Δ ++ Γ) left}
    {second : Syntax.Core.Val (Δ ++ Γ) right} {first' second'}
    (firstSquare : records.Square sites first first')
    (secondSquare : records.Square sites second second') :
    records.Square sites (.pair first second) (.pair first' second') := by
  intro region region' included safe
  obtain ⟨firstSafe', firstAt⟩ := firstSquare region region' included safe.pair_first
  obtain ⟨secondSafe', secondAt⟩ := secondSquare region region' included safe.pair_second
  refine ⟨Safe.pair firstSafe' secondSafe', fun point => ?_⟩
  rw [pairOn_apply _ _ _ firstSafe' secondSafe']
  refine Eq.trans ?_ (pairOn_apply _ _ _ safe.pair_first safe.pair_second _).symm
  exact (records.realize_product sites _ _).trans
    (congr (congrArg Prod.mk (firstAt point)) (secondAt point))

theorem _root_.RePPL.Ch.Defun.Records.square_projectFirst {Δ : Syntax.Core.Ctx}
    {left right : Syntax.Type.Ty} {child : Syntax.Core.Val (Δ ++ Γ) (.product left right)} {child'}
    (childSquare : records.Square sites child child') :
    records.Square sites (.projectFirst child) (.projectFirst child') := by
  intro region region' included safe
  obtain ⟨childSafe', childAt⟩ := childSquare region region' included safe.projectFirst_child
  refine ⟨Safe.projectFirst childSafe', fun point => ?_⟩
  rw [projectFirstOn_apply _ _ childSafe']
  refine Eq.trans ?_ (projectFirstOn_apply _ _ safe.projectFirst_child _).symm
  exact congrArg Prod.fst ((records.realize_product sites _ _).symm.trans (childAt point))

theorem _root_.RePPL.Ch.Defun.Records.square_projectSecond {Δ : Syntax.Core.Ctx}
    {left right : Syntax.Type.Ty} {child : Syntax.Core.Val (Δ ++ Γ) (.product left right)} {child'}
    (childSquare : records.Square sites child child') :
    records.Square sites (.projectSecond child) (.projectSecond child') := by
  intro region region' included safe
  obtain ⟨childSafe', childAt⟩ := childSquare region region' included safe.projectSecond_child
  refine ⟨Safe.projectSecond childSafe', fun point => ?_⟩
  rw [projectSecondOn_apply _ _ childSafe']
  refine Eq.trans ?_ (projectSecondOn_apply _ _ safe.projectSecond_child _).symm
  exact congrArg Prod.snd ((records.realize_product sites _ _).symm.trans (childAt point))

theorem _root_.RePPL.Ch.Defun.Records.square_inl {Δ : Syntax.Core.Ctx} {left right : Syntax.Type.Ty}
    {child : Syntax.Core.Val (Δ ++ Γ) left} {child'}
    (childSquare : records.Square sites child child') :
    records.Square sites (.inl (right := right) child) (.inl child') := by
  intro region region' included safe
  obtain ⟨childSafe', childAt⟩ := childSquare region region' included safe.inl_child
  refine ⟨Safe.inl childSafe', fun point => ?_⟩
  rw [inlOn_apply _ _ childSafe']
  refine Eq.trans ?_ (inlOn_apply _ _ safe.inl_child _).symm
  exact (records.realize_inl sites _ _).trans (congrArg Sum.inl (childAt point))

theorem _root_.RePPL.Ch.Defun.Records.square_inr {Δ : Syntax.Core.Ctx} {left right : Syntax.Type.Ty}
    {child : Syntax.Core.Val (Δ ++ Γ) right} {child'}
    (childSquare : records.Square sites child child') :
    records.Square sites (.inr (left := left) child) (.inr child') := by
  intro region region' included safe
  obtain ⟨childSafe', childAt⟩ := childSquare region region' included safe.inr_child
  refine ⟨Safe.inr childSafe', fun point => ?_⟩
  rw [inrOn_apply _ _ childSafe']
  refine Eq.trans ?_ (inrOn_apply _ _ safe.inr_child _).symm
  exact (records.realize_inr sites _ _).trans (congrArg Sum.inr (childAt point))

/-- A left payload of a translated scrutinee realizes as a left payload of the
source scrutinee. -/
theorem _root_.RePPL.Ch.Defun.Records.leftCases_included {Δ : Syntax.Core.Ctx}
    {left right : Syntax.Type.Ty} {region : Region (Δ ++ Γ)}
    {region' : Region (records.ctx (Δ ++ Γ))}
    (included : ∀ input, region' input → region (records.realizeEnv sites Δ input))
    {tag : Hom region.space (Types.space (.sum left right))}
    {tag' : Hom region'.space (Types.space (records.ty (.sum left right)))}
    (tagAt : ∀ point : region'.space.Carrier,
      records.realize sites (records.globalsOf sites Δ point.val) (.sum left right) (tag' point) =
        tag ⟨records.realizeEnv sites Δ point.val, included _ point.property⟩) :
    ∀ input,
      region'.leftCases tag' input →
        region.leftCases tag (records.realizeEnv sites (left :: Δ) input) :=
  fun input member =>
    ⟨included _ member.1,
      (tagAt ⟨input.2, member.1⟩).symm.trans
        ((congrArg (records.realize sites (records.globalsOf sites Δ input.2) (.sum left right))
            member.2).trans
          (records.realize_inl sites _ _))⟩

/-- A right payload of a translated scrutinee realizes as a right payload of
the source scrutinee. -/
theorem _root_.RePPL.Ch.Defun.Records.rightCases_included {Δ : Syntax.Core.Ctx}
    {left right : Syntax.Type.Ty} {region : Region (Δ ++ Γ)}
    {region' : Region (records.ctx (Δ ++ Γ))}
    (included : ∀ input, region' input → region (records.realizeEnv sites Δ input))
    {tag : Hom region.space (Types.space (.sum left right))}
    {tag' : Hom region'.space (Types.space (records.ty (.sum left right)))}
    (tagAt : ∀ point : region'.space.Carrier,
      records.realize sites (records.globalsOf sites Δ point.val) (.sum left right) (tag' point) =
        tag ⟨records.realizeEnv sites Δ point.val, included _ point.property⟩) :
    ∀ input,
      region'.rightCases tag' input →
        region.rightCases tag (records.realizeEnv sites (right :: Δ) input) :=
  fun input member =>
    ⟨included _ member.1,
      (tagAt ⟨input.2, member.1⟩).symm.trans
        ((congrArg (records.realize sites (records.globalsOf sites Δ input.2) (.sum left right))
            member.2).trans
          (records.realize_inr sites _ _))⟩

theorem _root_.RePPL.Ch.Defun.Records.square_valueSumCases {Δ : Syntax.Core.Ctx}
    {left right result : Syntax.Type.Ty} {scrutinee : Syntax.Core.Val (Δ ++ Γ) (.sum left right)}
    {first : Syntax.Core.Val ((left :: Δ) ++ Γ) result}
    {second : Syntax.Core.Val ((right :: Δ) ++ Γ) result} {scrutinee' first' second'}
    (scrutineeSquare : records.Square sites scrutinee scrutinee')
    (firstSquare : records.Square sites first first')
    (secondSquare : records.Square sites second second') :
    records.Square sites (.valueSumCases scrutinee first second)
      (.valueSumCases scrutinee' first' second') := by
  intro region region' included safe
  have scrutineeSafe := safe.valueSumCases_scrutinee
  obtain ⟨scrutineeSafe', scrutineeAt⟩ := scrutineeSquare region region' included scrutineeSafe
  obtain ⟨firstSafe', firstAt⟩ := firstSquare _ _
    (records.leftCases_included sites included scrutineeAt) safe.valueSumCases_first
  obtain ⟨secondSafe', secondAt⟩ := secondSquare _ _
    (records.rightCases_included sites included scrutineeAt) safe.valueSumCases_second
  refine ⟨Safe.valueSumCasesOn scrutineeSafe' firstSafe' secondSafe', fun point => ?_⟩
  cases tagged : meaningOn scrutinee' region' scrutineeSafe' point with
  | inl value =>
      have sourceTagged : meaningOn scrutinee region scrutineeSafe ⟨_, included _ point.property⟩ =
          .inl (records.realize sites (records.globalsOf sites Δ point.val) left value) :=
        (scrutineeAt point).symm.trans
          ((congrArg (records.realize sites _ (.sum left right)) tagged).trans
            (records.realize_inl sites _ _))
      exact (congrArg (records.realize sites (records.globalsOf sites Δ point.val) result)
          (valueSumCasesOn_left scrutinee' first' second' _ scrutineeSafe' firstSafe' point
            tagged)).trans
        ((firstAt ⟨(value, point.val), point.property, tagged⟩).trans (valueSumCasesOn_left
          scrutinee first second safe scrutineeSafe safe.valueSumCases_first _ sourceTagged).symm)
  | inr value =>
      have sourceTagged : meaningOn scrutinee region scrutineeSafe ⟨_, included _ point.property⟩ =
          .inr (records.realize sites (records.globalsOf sites Δ point.val) right value) :=
        (scrutineeAt point).symm.trans
          ((congrArg (records.realize sites _ (.sum left right)) tagged).trans
            (records.realize_inr sites _ _))
      exact (congrArg (records.realize sites (records.globalsOf sites Δ point.val) result)
          (valueSumCasesOn_right scrutinee' first' second' _ scrutineeSafe' secondSafe' point
            tagged)).trans
        ((secondAt ⟨(value, point.val), point.property, tagged⟩).trans (valueSumCasesOn_right
          scrutinee first second safe scrutineeSafe safe.valueSumCases_second _ sourceTagged).symm)

theorem _root_.RePPL.Ch.Defun.Records.square_ite {Δ : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    {condition : Syntax.Core.Val (Δ ++ Γ) .bool} {first second : Syntax.Core.Val (Δ ++ Γ) result}
    {condition' first' second'} (conditionSquare : records.Square sites condition condition')
    (firstSquare : records.Square sites first first')
    (secondSquare : records.Square sites second second') :
    records.Square sites (.ite condition first second) (.ite condition' first' second') := by
  intro region region' included safe
  have conditionSafe := safe.ite_condition
  obtain ⟨conditionSafe', conditionAt⟩ := conditionSquare region region' included conditionSafe
  have conditionEq : ∀ point : region'.space.Carrier,
      meaningOn condition' region' conditionSafe' point =
        meaningOn condition region conditionSafe ⟨_, included _ point.property⟩ := fun point =>
          (records.realize_bool sites _ _).symm.trans (conditionAt point)
  obtain ⟨firstSafe', firstAt⟩ := firstSquare
    (region.restrict (region.holds (meaningOn condition region conditionSafe)))
    (region'.restrict (region'.holds (meaningOn condition' region' conditionSafe')))
    (fun input member =>
      ⟨included _ member.1, (conditionEq ⟨input, member.1⟩).symm.trans member.2⟩)
    safe.ite_first
  obtain ⟨secondSafe', secondAt⟩ := secondSquare
    (region.restrict
      (Measure.Set.complement (region.holds (meaningOn condition region conditionSafe))))
    (region'.restrict
      (Measure.Set.complement (region'.holds (meaningOn condition' region' conditionSafe'))))
    (fun input member =>
      ⟨included _ member.1, fun holds => member.2 ((conditionEq ⟨input, member.1⟩).trans holds)⟩)
    safe.ite_second
  refine ⟨Safe.iteOn conditionSafe' firstSafe' secondSafe', fun point => ?_⟩
  cases holds : meaningOn condition' region' conditionSafe' point with
  | true =>
      exact (congrArg (records.realize sites (records.globalsOf sites Δ point.val) result)
          (iteOn_true condition' first' second' _ conditionSafe' firstSafe' point holds)).trans
        ((firstAt ⟨point.val, point.property, holds⟩).trans (iteOn_true condition first second safe
          conditionSafe safe.ite_first _ ((conditionEq point).symm.trans holds)).symm)
  | false =>
      exact (congrArg (records.realize sites (records.globalsOf sites Δ point.val) result)
          (iteOn_false condition' first' second' _ conditionSafe' secondSafe' point holds)).trans
        ((secondAt ⟨point.val, point.property,
            fun inside => Bool.false_ne_true (holds.symm.trans inside)⟩).trans
          (iteOn_false condition first second safe conditionSafe safe.ite_second _
            ((conditionEq point).symm.trans holds)).symm)

/-! ### Tensors and trees -/

theorem _root_.RePPL.Ch.Defun.Records.square_tabulate {Δ : Syntax.Core.Ctx}
    {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    {body : Syntax.Core.Val ((.index shape :: Δ) ++ Γ) element} {body'}
    (bodySquare : records.Square sites body body') :
    records.Square sites (.tabulate body) (.tabulate body') := by
  intro region region' included safe
  obtain ⟨bodySafe', bodyAt⟩ := bodySquare (region.extend (.index shape))
    (region'.extend (.index shape)) (fun input member => included input.2 member)
    safe.tabulate_body
  refine ⟨Safe.tabulateOn bodySafe', fun point => ?_⟩
  apply Hom.ext
  intro index
  exact (records.realize_tensor_apply sites _
      (meaningOn (Syntax.Core.Phrase.tabulate body') region' (Safe.tabulateOn bodySafe') point)
      index).trans
    ((congrArg _ (tabulateOn_apply body' _ bodySafe' point index)).trans
      ((bodyAt ⟨(index, point.val), point.property⟩).trans
        ((congrArg
            (fun position =>
              meaningOn body (region.extend (.index shape)) safe.tabulate_body
                ⟨(position, records.realizeEnv sites Δ point.val), included _ point.property⟩)
            (records.realize_index sites _ index)).trans
          (tabulateOn_apply body safe safe.tabulate_body ⟨_, included _ point.property⟩
            index).symm)))

theorem _root_.RePPL.Ch.Defun.Records.square_tensorIndex {Δ : Syntax.Core.Ctx}
    {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    {tensor : Syntax.Core.Val (Δ ++ Γ) (.tensor shape element)}
    {index : Syntax.Core.Val (Δ ++ Γ) (.index shape)} {tensor' index'}
    (tensorSquare : records.Square sites tensor tensor')
    (indexSquare : records.Square sites index index') :
    records.Square sites (.tensorIndex tensor index) (.tensorIndex tensor' index') := by
  intro region region' included safe
  obtain ⟨tensorSafe', tensorAt⟩ := tensorSquare region region' included safe.tensorIndex_tensor
  obtain ⟨indexSafe', indexAt⟩ := indexSquare region region' included safe.tensorIndex_index
  refine ⟨Safe.tensorIndex tensorSafe' indexSafe', fun point => ?_⟩
  have tensorEq : records.realize sites (records.globalsOf sites Δ point.val)
        (.tensor shape element) (meaningOn tensor' region' tensorSafe' point) =
      meaningOn tensor region safe.tensorIndex_tensor ⟨_, included _ point.property⟩ :=
    tensorAt point
  have indexEq : meaningOn index' region' indexSafe' point =
      meaningOn index region safe.tensorIndex_index ⟨_, included _ point.property⟩ :=
    (records.realize_index sites _ _).symm.trans (indexAt point)
  show records.realize sites (records.globalsOf sites Δ point.val) element
      (meaningOn (Syntax.Core.Phrase.tensorIndex tensor' index') region' _ point) = _
  refine Eq.trans ?_
    (tensorIndexOn_apply tensor index safe safe.tensorIndex_tensor safe.tensorIndex_index _).symm
  rw [tensorIndexOn_apply tensor' index' _ tensorSafe' indexSafe',
    ← records.realize_tensor_apply sites, tensorEq, indexEq]

theorem _root_.RePPL.Ch.Defun.Records.square_dotGeneral {Δ : Syntax.Core.Ctx}
    {lhsShape rhsShape outShape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    (spec : Syntax.Core.DotGeneralSpec) (numeric : Syntax.Core.Numeric element)
    (valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape))
    {lhs : Syntax.Core.Val (Δ ++ Γ) (.tensor lhsShape element)}
    {rhs : Syntax.Core.Val (Δ ++ Γ) (.tensor rhsShape element)} {lhs' rhs'}
    (lhsSquare : records.Square sites lhs lhs')
    (rhsSquare : records.Square sites rhs rhs') :
    records.Square sites (.dotGeneral spec numeric valid lhs rhs)
      (records.dotGeneralCode spec numeric valid lhs' rhs') := by
  intro region region' included safe
  obtain ⟨lhsSafe', lhsAt⟩ := lhsSquare region region' included safe.dotGeneral_lhs
  obtain ⟨rhsSafe', rhsAt⟩ := rhsSquare region region' included safe.dotGeneral_rhs
  have elementFree : Records.closureFree element = true := by cases numeric <;> rfl
  have translated : Safe (records.dotGeneralCode spec numeric valid lhs' rhs') region' := by
    cases numeric <;> exact Safe.dotGeneral _ _ _ lhsSafe' rhsSafe'
  have unfolded : ∀ point,
      meaningOn (records.dotGeneralCode spec numeric valid lhs' rhs') region' translated point =
        Realize.castHom
          (Records.translate_of_closureFree records.record (ty := .tensor outShape element)
            elementFree).symm
          (Operations.dotGeneral spec numeric valid.down
            (Realize.castHom
              (Records.translate_of_closureFree records.record (ty := .tensor lhsShape element)
                elementFree)
              (meaningOn lhs' region' lhsSafe' point),
             Realize.castHom
              (Records.translate_of_closureFree records.record (ty := .tensor rhsShape element)
                elementFree)
              (meaningOn rhs' region' rhsSafe' point))) := by
    intro point
    cases numeric <;> exact (dotGeneralOn_apply _ _ _ _ _ _ lhsSafe' rhsSafe' point).trans rfl
  refine ⟨translated, fun point => ?_⟩
  have lhsEq : Realize.castHom
        (Records.translate_of_closureFree records.record (ty := .tensor lhsShape element) elementFree)
        (meaningOn lhs' region' lhsSafe' point) =
      meaningOn lhs region safe.dotGeneral_lhs ⟨_, included _ point.property⟩ :=
    (records.realize_closureFree_apply sites _ (.tensor lhsShape element) elementFree _).symm.trans
      (lhsAt point)
  have rhsEq : Realize.castHom
        (Records.translate_of_closureFree records.record (ty := .tensor rhsShape element) elementFree)
        (meaningOn rhs' region' rhsSafe' point) =
      meaningOn rhs region safe.dotGeneral_rhs ⟨_, included _ point.property⟩ :=
    (records.realize_closureFree_apply sites _ (.tensor rhsShape element) elementFree _).symm.trans
      (rhsAt point)
  show records.realize sites (records.globalsOf sites Δ point.val) (.tensor outShape element)
      (meaningOn (records.dotGeneralCode spec numeric valid lhs' rhs') region' translated point) =
    meaningOn (Syntax.Core.Phrase.dotGeneral spec numeric valid lhs rhs) region safe
      ⟨_, included _ point.property⟩
  refine Eq.trans ?_
    (dotGeneralOn_apply spec numeric valid lhs rhs safe safe.dotGeneral_lhs safe.dotGeneral_rhs _).symm
  rw [unfolded, records.realize_closureFree_apply sites _ (.tensor outShape element) elementFree,
    Semantics.castHom_apply_symm, lhsEq, rhsEq]

theorem _root_.RePPL.Ch.Defun.Records.square_scatterAdd {Δ : Syntax.Core.Ctx}
    {targetShape updateShape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    (numeric : Syntax.Core.Numeric element)
    {baseTensor : Syntax.Core.Val (Δ ++ Γ) (.tensor targetShape element)}
    {indices : Syntax.Core.Val (Δ ++ Γ) (.tensor updateShape (.index targetShape))}
    {updates : Syntax.Core.Val (Δ ++ Γ) (.tensor updateShape element)}
    {baseTensor' indices' updates'}
    (baseSquare : records.Square sites baseTensor baseTensor')
    (indicesSquare : records.Square sites indices indices')
    (updatesSquare : records.Square sites updates updates') :
    records.Square sites (.scatterAdd numeric baseTensor indices updates)
      (records.scatterAddCode numeric baseTensor' indices' updates') := by
  intro region region' included safe
  obtain ⟨baseSafe', baseAt⟩ := baseSquare region region' included safe.scatterAdd_base
  obtain ⟨indicesSafe', indicesAt⟩ := indicesSquare region region' included safe.scatterAdd_indices
  obtain ⟨updatesSafe', updatesAt⟩ := updatesSquare region region' included safe.scatterAdd_updates
  have elementFree : Records.closureFree element = true := by cases numeric <;> rfl
  have indicesFree : Records.closureFree (.tensor updateShape (.index targetShape)) = true := rfl
  have translated : Safe (records.scatterAddCode numeric baseTensor' indices' updates') region' := by
    cases numeric <;> exact Safe.scatterAdd _ baseSafe' indicesSafe' updatesSafe'
  have unfolded : ∀ point,
      meaningOn (records.scatterAddCode numeric baseTensor' indices' updates') region' translated point =
        Realize.castHom
          (Records.translate_of_closureFree records.record (ty := .tensor targetShape element)
            elementFree).symm
          (Operations.scatterAdd numeric
            (Realize.castHom
              (Records.translate_of_closureFree records.record (ty := .tensor targetShape element)
                elementFree)
              (meaningOn baseTensor' region' baseSafe' point),
             (Realize.castHom
              (Records.translate_of_closureFree records.record
                (ty := .tensor updateShape (.index targetShape)) indicesFree)
              (meaningOn indices' region' indicesSafe' point),
              Realize.castHom
                (Records.translate_of_closureFree records.record (ty := .tensor updateShape element)
                  elementFree)
                (meaningOn updates' region' updatesSafe' point)))) := by
    intro point
    cases numeric <;> exact (scatterAddOn_apply _ _ _ _ _ baseSafe' indicesSafe' updatesSafe' point).trans rfl
  refine ⟨translated, fun point => ?_⟩
  have baseEq : Realize.castHom
        (Records.translate_of_closureFree records.record (ty := .tensor targetShape element) elementFree)
        (meaningOn baseTensor' region' baseSafe' point) =
      meaningOn baseTensor region safe.scatterAdd_base ⟨_, included _ point.property⟩ :=
    (records.realize_closureFree_apply sites _ (.tensor targetShape element) elementFree _).symm.trans
      (baseAt point)
  have indicesEq : Realize.castHom
        (Records.translate_of_closureFree records.record
          (ty := .tensor updateShape (.index targetShape)) indicesFree)
        (meaningOn indices' region' indicesSafe' point) =
      meaningOn indices region safe.scatterAdd_indices ⟨_, included _ point.property⟩ :=
    (records.realize_closureFree_apply sites _ (.tensor updateShape (.index targetShape))
      indicesFree _).symm.trans (indicesAt point)
  have updatesEq : Realize.castHom
        (Records.translate_of_closureFree records.record (ty := .tensor updateShape element) elementFree)
        (meaningOn updates' region' updatesSafe' point) =
      meaningOn updates region safe.scatterAdd_updates ⟨_, included _ point.property⟩ :=
    (records.realize_closureFree_apply sites _ (.tensor updateShape element) elementFree _).symm.trans
      (updatesAt point)
  show records.realize sites (records.globalsOf sites Δ point.val) (.tensor targetShape element)
      (meaningOn (records.scatterAddCode numeric baseTensor' indices' updates') region' translated point) =
    meaningOn (Syntax.Core.Phrase.scatterAdd numeric baseTensor indices updates) region safe
      ⟨_, included _ point.property⟩
  refine Eq.trans ?_
    (scatterAddOn_apply numeric baseTensor indices updates safe safe.scatterAdd_base
      safe.scatterAdd_indices safe.scatterAdd_updates _).symm
  rw [unfolded, records.realize_closureFree_apply sites _ (.tensor targetShape element) elementFree,
    Semantics.castHom_apply_symm, baseEq, indicesEq, updatesEq]

theorem _root_.RePPL.Ch.Defun.Records.square_roll {Δ : Syntax.Core.Ctx}
    {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children} {sort : Nat}
    {child : Syntax.Core.Val (Δ ++ Γ) (Syntax.Type.Ty.layer children fields sort)} {child'}
    (childSquare : records.Square sites child child') :
    records.Square sites (.roll child)
      (.roll (Translate.castVal (Records.translate_layer records.record children fields sort)
        child')) := by
  intro region region' included safe
  obtain ⟨childSafe', childAt⟩ := childSquare region region' included safe.roll_child
  have castSafe :=
    Semantics.safe_castVal (Records.translate_layer records.record children fields sort) childSafe'
  refine ⟨Safe.roll castSafe, fun point => ?_⟩
  refine (congrArg
      (records.realize sites (records.globalsOf sites Δ point.val) (.data children fields sort))
      ((rollOn_apply _ (Safe.roll castSafe) castSafe point).trans (congrArg
        (Data.roll (Records.translateFields records.record fields) sort)
        (Semantics.meaningOn_castVal _ child' childSafe' castSafe point)))).trans
    ?_
  refine (records.realize_roll sites _ fields sort _).trans ?_
  exact (congrArg (Data.roll fields sort) (childAt point)).trans
    (rollOn_apply child safe safe.roll_child _).symm

theorem _root_.RePPL.Ch.Defun.Records.square_unroll {Δ : Syntax.Core.Ctx}
    {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children} {sort : Nat}
    {layer : Syntax.Type.Ty} {child : Syntax.Core.Val (Δ ++ Γ) (.data children fields sort)}
    (same : Syntax.Type.Ty.layer children fields sort = layer) {child'}
    (childSquare : records.Square sites child child') :
    records.Square sites (.unroll child ⟨same⟩)
      (.unroll child'
        ⟨(Records.translate_layer records.record children fields sort).symm.trans
            (congrArg records.ty same)⟩) := by
  subst same
  intro region region' included safe
  obtain ⟨childSafe', childAt⟩ := childSquare region region' included safe.unroll_child
  refine ⟨Safe.unroll childSafe', fun point => ?_⟩
  refine (congrArg
      (records.realize sites (records.globalsOf sites Δ point.val)
        (Syntax.Type.Ty.layer children fields sort))
      (Semantics.meaningOn_unroll _ child' _ childSafe' point)).trans
    ?_
  refine (records.realize_unroll sites _ fields sort _).trans ?_
  exact (congrArg (Data.unroll fields sort) (childAt point)).trans
    (unrollOn_apply child safe safe.unroll_child _).symm

theorem _root_.RePPL.Ch.Defun.Records.square_fold {Δ : Syntax.Core.Ctx}
    {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children}
    {results : List Syntax.Type.Ty} {sort : Nat} {result : Syntax.Type.Ty}
    (same : results.getD sort .unit = result)
    {bodies : (sort : Fin children.length) →
      Syntax.Core.Val
        ((Syntax.Type.Ty.sumOf ((fields.at sort).parts fun child => results.getD child .unit) ::
            Δ) ++ Γ)
        (results.getD sort .unit)}
    {tree : Syntax.Core.Val (Δ ++ Γ) (.data children fields sort)}
    {bodies' : (sort : Fin children.length) →
      Syntax.Core.Phrase
        (records.ctx ((Syntax.Type.Ty.sumOf
              ((fields.at sort).parts fun child => results.getD child .unit) :: Δ) ++ Γ))
        (records.judgment (.val (results.getD sort .unit)))}
    {tree'} (bodySquares : ∀ sort, records.Square sites (bodies sort) (bodies' sort))
    (treeSquare : records.Square sites tree tree') :
    records.Square sites
      (.fold
        (Translate.lamAlgebra (fun child => results.getD child .unit) fields
          (fun sort => results.getD sort .unit) bodies)
        tree ⟨same⟩)
      (.fold (results := results.map records.ty)
        (Translate.lamAlgebra (fun child => (results.map records.ty).getD child .unit)
          (Records.translateFields records.record fields)
          (fun sort => (results.map records.ty).getD sort .unit) fun sort =>
            Translate.castPhrase
              (congrArg (· :: records.ctx (Δ ++ Γ))
                (Records.translate_layerOver records.record fields
                  (Records.translate_getD records.record results) sort))
              (congrArg Syntax.Core.Judgment.val
                (Records.translate_getD records.record results sort))
              (bodies' sort))
        tree'
        ⟨(Records.translate_getD records.record results sort).symm.trans
            (congrArg records.ty same)⟩) := by
  subst same
  intro region region' included safe
  have layerSame : ∀ layerSort : Fin children.length,
      records.ty (fields.layerOver (fun child => results.getD child .unit) layerSort) =
        (Records.translateFields records.record fields).layerOver
          (fun child => (results.map records.ty).getD child .unit) layerSort := fun layerSort =>
            Records.translate_layerOver records.record fields
              (Records.translate_getD records.record results) layerSort
  have contextSame : ∀ layerSort : Fin children.length,
      records.ty (fields.layerOver (fun child => results.getD child .unit) layerSort) ::
          records.ctx (Δ ++ Γ) =
        (Records.translateFields records.record fields).layerOver
            (fun child => (results.map records.ty).getD child .unit) layerSort ::
          records.ctx (Δ ++ Γ) := fun layerSort =>
            congrArg (· :: records.ctx (Δ ++ Γ)) (layerSame layerSort)
  have sourceBodySafe := Semantics.lamAlgebra_body_safe (fun child => results.getD child .unit)
    fields (fun sort => results.getD sort .unit) bodies safe.fold_algebra
  have bodyAt := fun layerSort : Fin children.length =>
    bodySquares layerSort (region.extend _)
      (fun input =>
        (region'.extend ((Records.translateFields records.record fields).layerOver
            (fun child => (results.map records.ty).getD child .unit) layerSort))
          (castEnv (contextSame layerSort) input))
      (fun input member => by
        rw [castEnv_cons (layerSame layerSort) rfl (contextSame layerSort) input] at member
        exact included input.2 member) (sourceBodySafe layerSort)
  have bodySafe' := fun layerSort : Fin children.length =>
    (bodyAt layerSort).elim fun translated _ => translated
  have targetBodiesSafe := fun layerSort : Fin children.length =>
    safe_castPhrase (contextSame layerSort)
      (Records.translate_getD records.record results layerSort) (bodySafe' layerSort)
  have algebraSafe' := Semantics.safe_lamAlgebra (region := region')
    (fun child => (results.map records.ty).getD child .unit)
    (Records.translateFields records.record fields)
    (fun sort => (results.map records.ty).getD sort .unit) _ targetBodiesSafe
  obtain ⟨treeSafe', treeAt⟩ := treeSquare region region' included safe.fold_tree
  have translated := Safe.fold
    (same := ⟨(Records.translate_getD records.record results sort).symm.trans
        (congrArg records.ty rfl)⟩)
    algebraSafe' treeSafe'
  refine ⟨translated, fun point => ?_⟩
  have claim : ∀ treeSort
      (target : (Types.space
        (.data children (Records.translateFields records.record fields) treeSort)).Carrier),
      records.realize sites (records.globalsOf sites Δ point.val) (results.getD treeSort .unit)
          (Realize.castHom (Records.translate_getD records.record results treeSort).symm
            (Data.fold (Records.translateFields records.record fields) (results.map records.ty)
              treeSort (target, meaningOn _ region' algebraSafe' point))) =
        Data.fold fields results treeSort
          (records.realize sites (records.globalsOf sites Δ point.val)
              (.data children fields treeSort) target,
            meaningOn _ region safe.fold_algebra ⟨_, included _ point.property⟩) := by
    intro treeSort target
    refine Data.induction (Records.translateFields records.record fields)
      (motive := fun treeSort target =>
        records.realize sites (records.globalsOf sites Δ point.val) (results.getD treeSort .unit)
            (Realize.castHom (Records.translate_getD records.record results treeSort).symm
              (Data.fold (Records.translateFields records.record fields) (results.map records.ty)
                treeSort (target, meaningOn _ region' algebraSafe' point))) =
          Data.fold fields results treeSort
            (records.realize sites (records.globalsOf sites Δ point.val)
                (.data children fields treeSort) target,
              meaningOn _ region safe.fold_algebra ⟨_, included _ point.property⟩))
      (fun layerSort layer below => ?_) target
    have bound := Semantics.lt_of_layer
      (.data children (Records.translateFields records.record fields))
      (Records.translateFields records.record fields) layerSort layer
    have rolled : records.realize sites (records.globalsOf sites Δ point.val)
          (.data children fields layerSort)
          (Data.roll (Records.translateFields records.record fields) layerSort layer) =
        Data.roll fields layerSort
          (records.realize sites (records.globalsOf sites Δ point.val)
            (Syntax.Type.Ty.layer children fields layerSort)
            (Realize.castHom (Records.translate_layer records.record children fields layerSort).symm
              layer)) := by
      have rollEq := records.realize_roll sites (records.globalsOf sites Δ point.val) fields
        layerSort
        (Realize.castHom (Records.translate_layer records.record children fields layerSort).symm
          layer)
      rwa [Semantics.castHom_apply_symm] at rollEq
    have opened : Fields.openLayerHom (.data children fields) fields layerSort
          (records.realize sites (records.globalsOf sites Δ point.val)
            (Syntax.Type.Ty.layer children fields layerSort)
            (Realize.castHom (Records.translate_layer records.record children fields layerSort).symm
              layer)) =
        records.realizeLayer sites (records.globalsOf sites Δ point.val) fields
          (child := .data children fields)
          (child' := .data children (Records.translateFields records.record fields)) (fun _ => rfl)
          layerSort
          (Fields.openLayerHom (.data children (Records.translateFields records.record fields))
            (Records.translateFields records.record fields) layerSort layer) := by
      have openEq := Records.openLayerFields_realize records sites
        (records.globalsOf sites Δ point.val) (child := .data children fields)
        (child' := .data children (Records.translateFields records.record fields)) (fun _ => rfl)
        fields layerSort (Records.translate_layer records.record children fields layerSort)
        (Realize.castHom (Records.translate_layer records.record children fields layerSort).symm
          layer)
      exact openEq.trans (congrArg
        (fun value =>
          records.realizeLayer sites (records.globalsOf sites Δ point.val) fields
            (child := .data children fields)
            (child' := .data children (Records.translateFields records.record fields))
            (fun _ => rfl) layerSort
            (Fields.openLayerHom (.data children (Records.translateFields records.record fields))
              (Records.translateFields records.record fields) layerSort value))
        (Semantics.castHom_cancel
          (Records.translate_layer records.record children fields layerSort).symm
          (Records.translate_layer records.record children fields layerSort) layer))
    have mapped : records.realizeLayer sites (records.globalsOf sites Δ point.val) fields
          (Records.translate_getD records.record results) layerSort
          (Space.treeLayerMap
            (Fields.signatureFields (Records.translateFields records.record fields))
            (Data.fold (Records.translateFields records.record fields) (results.map records.ty))
            layerSort
            (Fields.openLayerHom (.data children (Records.translateFields records.record fields))
                (Records.translateFields records.record fields) layerSort layer,
              meaningOn _ region' algebraSafe' point)) =
        Space.treeLayerMap (Fields.signatureFields fields) (Data.fold fields results) layerSort
          (records.realizeLayer sites (records.globalsOf sites Δ point.val) fields
              (child := .data children fields)
              (child' := .data children (Records.translateFields records.record fields))
              (fun _ => rfl) layerSort
              (Fields.openLayerHom (.data children (Records.translateFields records.record fields))
                (Records.translateFields records.record fields) layerSort layer),
            meaningOn _ region safe.fold_algebra ⟨_, included _ point.property⟩) :=
      Sigma.ext rfl (heq_of_eq (Prod.ext rfl (funext fun index => below index)))
    have closed := Records.closeLayerFields_realize records sites
      (records.globalsOf sites Δ point.val) (Records.translate_getD records.record results) fields
      layerSort (layerSame ⟨layerSort, bound⟩)
      (Space.treeLayerMap (Fields.signatureFields (Records.translateFields records.record fields))
        (Data.fold (Records.translateFields records.record fields) (results.map records.ty))
        layerSort
        (Fields.openLayerHom (.data children (Records.translateFields records.record fields))
            (Records.translateFields records.record fields) layerSort layer,
          meaningOn _ region' algebraSafe' point))
    rw [mapped] at closed
    have bodyEq : ∀ input member,
        input =
            (Realize.castHom (layerSame ⟨layerSort, bound⟩).symm
                (Fields.closeLayerHom (fun child => (results.map records.ty).getD child .unit)
                  (Records.translateFields records.record fields) layerSort
                  (Space.treeLayerMap
                    (Fields.signatureFields (Records.translateFields records.record fields))
                    (Data.fold (Records.translateFields records.record fields)
                      (results.map records.ty))
                    layerSort
                    (Fields.openLayerHom
                        (.data children (Records.translateFields records.record fields))
                        (Records.translateFields records.record fields) layerSort layer,
                      meaningOn _ region' algebraSafe' point))),
              point.val) →
          records.realize sites (records.globalsOf sites Δ point.val) (results.getD layerSort .unit)
              (meaningOn (bodies' ⟨layerSort, bound⟩) _ (bodySafe' ⟨layerSort, bound⟩)
                ⟨input, member⟩) =
            meaningOn (bodies ⟨layerSort, bound⟩) (region.extend _)
              (sourceBodySafe ⟨layerSort, bound⟩)
              ⟨(Fields.closeLayerHom (fun child => results.getD child .unit) fields layerSort
                    (Space.treeLayerMap (Fields.signatureFields fields) (Data.fold fields results)
                      layerSort
                      (records.realizeLayer sites (records.globalsOf sites Δ point.val) fields
                          (child := .data children fields)
                          (child' := .data children (Records.translateFields records.record fields))
                          (fun _ => rfl) layerSort
                          (Fields.openLayerHom
                            (.data children (Records.translateFields records.record fields))
                            (Records.translateFields records.record fields) layerSort layer),
                        meaningOn _ region safe.fold_algebra ⟨_, included _ point.property⟩)),
                  records.realizeEnv sites Δ point.val),
                included _ point.property⟩ := by
      intro input member inputEq
      subst inputEq
      obtain ⟨_, agrees⟩ := bodyAt ⟨layerSort, bound⟩
      exact (agrees ⟨_, member⟩).trans (congrArg
        (fun layerValue =>
          meaningOn (bodies ⟨layerSort, bound⟩) (region.extend _)
            (sourceBodySafe ⟨layerSort, bound⟩)
            ⟨(layerValue, records.realizeEnv sites Δ point.val), included _ point.property⟩)
        closed)
    rw [rolled]
    refine (congrArg
        (fun value =>
          records.realize sites (records.globalsOf sites Δ point.val) (results.getD layerSort .unit)
            (Realize.castHom (Records.translate_getD records.record results layerSort).symm value))
        ((Semantics.algebraAt_lamAlgebra (fun child => (results.map records.ty).getD child .unit)
            (Records.translateFields records.record fields)
            (fun sort => (results.map records.ty).getD sort .unit) _ targetBodiesSafe algebraSafe'
            point ⟨layerSort, bound⟩
            (Fields.closeLayerHom (fun child => (results.map records.ty).getD child .unit)
              (Records.translateFields records.record fields) layerSort
              (Space.treeLayerMap
                (Fields.signatureFields (Records.translateFields records.record fields))
                (Data.fold (Records.translateFields records.record fields) (results.map records.ty))
                layerSort
                (Fields.openLayerHom
                    (.data children (Records.translateFields records.record fields))
                    (Records.translateFields records.record fields) layerSort layer,
                  meaningOn _ region' algebraSafe' point)))).trans
          (meaningOn_castPhrase (contextSame ⟨layerSort, bound⟩)
            (Records.translate_getD records.record results layerSort) _
            (bodySafe' ⟨layerSort, bound⟩) (targetBodiesSafe ⟨layerSort, bound⟩) _))).trans
      ?_
    rw [Semantics.castHom_cancel]
    refine (bodyEq _ _
        (castEnv_cons (layerSame ⟨layerSort, bound⟩).symm rfl (contextSame ⟨layerSort, bound⟩).symm
          _)).trans
      ?_
    refine Eq.trans ?_
      (congrArg
        (fun layerValue =>
          Data.fold fields results layerSort
            (Data.roll fields layerSort layerValue,
              meaningOn _ region safe.fold_algebra ⟨_, included _ point.property⟩))
        rfl)
    show _ = Fields.algebraAtHom (fun child => results.getD child .unit) fields
        (fun sort => results.getD sort .unit) layerSort
        (meaningOn _ region safe.fold_algebra ⟨_, included _ point.property⟩)
        (Fields.closeLayerHom (fun child => results.getD child .unit) fields layerSort
          (Space.treeLayerMap (Fields.signatureFields fields) (Data.fold fields results) layerSort
            (Fields.openLayerHom (.data children fields) fields layerSort
                (records.realize sites (records.globalsOf sites Δ point.val)
                  (Syntax.Type.Ty.layer children fields layerSort)
                  (Realize.castHom
                    (Records.translate_layer records.record children fields layerSort).symm layer)),
              meaningOn _ region safe.fold_algebra ⟨_, included _ point.property⟩)))
    rw [opened]
    exact (Semantics.algebraAt_lamAlgebra (fun child => results.getD child .unit) fields
      (fun sort => results.getD sort .unit) bodies sourceBodySafe safe.fold_algebra
      ⟨_, included _ point.property⟩ ⟨layerSort, bound⟩ _).symm
  refine (congrArg
      (records.realize sites (records.globalsOf sites Δ point.val) (results.getD sort .unit))
      (Semantics.meaningOn_fold _ _ tree' translated algebraSafe' treeSafe' point)).trans
    ?_
  refine Eq.trans ?_ (foldOn_apply _ tree safe safe.fold_algebra safe.fold_tree _).symm
  rw [← treeAt point]
  exact claim sort _

theorem _root_.RePPL.Ch.Defun.Records.square_argsNil {Δ : Syntax.Core.Ctx} :
    records.Square sites (Δ := Δ) .argsNil .argsNil :=
  fun _ _ _ _ => ⟨Safe.argsNil, fun _ => rfl⟩

theorem _root_.RePPL.Ch.Defun.Records.square_argsCons {Δ : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    {types : List Syntax.Type.Ty} {first : Syntax.Core.Val (Δ ++ Γ) ty}
    {rest : Syntax.Core.Phrase (Δ ++ Γ) (.args types)} {first' rest'}
    (firstSquare : records.Square sites first first')
    (restSquare : records.Square sites rest rest') :
    records.Square sites (.argsCons first rest) (.argsCons first' rest') := by
  intro region region' included safe
  obtain ⟨firstSafe', firstAt⟩ := firstSquare region region' included safe.argsCons_first
  obtain ⟨restSafe', restAt⟩ := restSquare region region' included safe.argsCons_rest
  refine ⟨Safe.argsCons firstSafe' restSafe', fun point => ?_⟩
  refine Eq.trans ?_
    (argsConsOn_apply first rest safe safe.argsCons_first safe.argsCons_rest _).symm
  rw [argsConsOn_apply first' rest' _ firstSafe' restSafe']
  exact congr (congrArg Prod.mk (firstAt point)) (restAt point)

/-! ### Laws -/

theorem _root_.RePPL.Ch.Defun.Records.square_ret {Δ : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    {value : Syntax.Core.Val (Δ ++ Γ) result} {value'}
    (valueSquare : records.Square sites value value') :
    records.Square sites (.ret value) (.ret value') := by
  intro region region' included safe
  obtain ⟨valueSafe', valueAt⟩ := valueSquare region region' included safe.ret_value
  refine ⟨Safe.ret valueSafe', fun point => ?_⟩
  refine Eq.trans ?_ (ret_apply value safe _).symm
  rw [ret_apply value' _ point]
  exact (Semantics.laws_map_unit .prob _ _).trans (congrArg (Laws.unit .prob _) (valueAt point))

theorem _root_.RePPL.Ch.Defun.Records.square_prim {Δ : Syntax.Core.Ctx}
    (primitive : Syntax.Core.Prim)
    {arguments : Syntax.Core.Phrase (Δ ++ Γ) (.args primitive.parameters)} {arguments'}
    (argumentsSquare : records.Square sites arguments arguments') :
    records.Square sites (.prim primitive arguments) (records.primCode primitive arguments') := by
  intro region region' included safe
  obtain ⟨argumentsSafe', argumentsAt⟩ :=
    argumentsSquare region region' included safe.prim_arguments
  cases primitive with
  | uniform =>
      refine ⟨Safe.prim _ argumentsSafe', fun point => ?_⟩
      show Laws.map .prob
          (records.realize sites (records.globalsOf sites Δ point.val) (.real .unitInterval))
          (meaningOn (Syntax.Core.Phrase.prim .uniform arguments') region' _ point) = _
      refine Eq.trans ?_ (primOn_apply _ arguments safe safe.prim_arguments _).symm
      refine (congrArg _ (primOn_apply .uniform arguments' _ argumentsSafe' point)).trans ?_
      rw [records.realize_real_hom sites, Semantics.laws_map_id] <;> rfl
  | require requirement =>
      cases requirement with
      | positiveTotal shape =>
          refine ⟨Safe.prim _ argumentsSafe', fun point => ?_⟩
          have valueAt : records.realize sites (records.globalsOf sites Δ point.val)
                (.tensor shape (.real .nonneg))
                (meaningOn arguments' region' argumentsSafe' point).1 =
              (meaningOn arguments region safe.prim_arguments ⟨_, included _ point.property⟩).1 :=
            congrArg Prod.fst (argumentsAt point)
          have targetAt :=
            (primOn_apply (.require (.positiveTotal shape)) arguments' (Safe.prim _ argumentsSafe')
                argumentsSafe' point).trans
              (primitiveValue_require_apply (.positiveTotal shape) _)
          have sourceAt :=
            (primOn_apply (.require (.positiveTotal shape)) arguments safe safe.prim_arguments
                ⟨_, included _ point.property⟩).trans
              (primitiveValue_require_apply (.positiveTotal shape) _)
          exact (congrArg
              (Laws.map .prob
                (records.realize sites (records.globalsOf sites Δ point.val)
                  (.tensor shape (.real .nonneg))))
              targetAt).trans
            ((Semantics.laws_map_unit .prob _ _).trans
              ((congrArg (Laws.unit .prob _) valueAt).trans sourceAt.symm))

theorem _root_.RePPL.Ch.Defun.Records.square_score {Δ : Syntax.Core.Ctx}
    {weight : Syntax.Core.Val (Δ ++ Γ) (.real .nonneg)} {weight'}
    (weightSquare : records.Square sites weight weight') :
    records.Square sites (.score weight) (.score weight') := by
  intro region region' included safe
  obtain ⟨weightSafe', weightAt⟩ := weightSquare region region' included safe.score_weight
  refine ⟨Safe.score weightSafe', fun point => ?_⟩
  have weightEq : meaningOn weight' region' weightSafe' point =
      meaningOn weight region safe.score_weight ⟨_, included _ point.property⟩ :=
    (records.realize_real sites _ _).symm.trans (weightAt point)
  show Laws.map .sfin (records.realize sites (records.globalsOf sites Δ point.val) .unit)
      (meaningOn (Syntax.Core.Phrase.score weight') region' _ point) = _
  refine Eq.trans ?_ (scoreOn_apply weight safe safe.score_weight _).symm
  rw [scoreOn_apply weight' _ weightSafe', records.realize_unit_hom sites, Semantics.laws_map_id,
    weightEq]

theorem _root_.RePPL.Ch.Defun.Records.square_lift {Δ : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    {body : Syntax.Core.Code (Δ ++ Γ) .prob result} {body'}
    (bodySquare : records.Square sites body body') :
    records.Square sites (.lift body) (.lift body') := by
  intro region region' included safe
  obtain ⟨bodySafe', bodyAt⟩ := bodySquare region region' included safe.lift_body
  refine ⟨Safe.lift bodySafe', fun point => ?_⟩
  refine Eq.trans ?_ (lift_apply body safe _).symm
  rw [lift_apply body' _ point]
  exact (SFinite.ofProbability_map _ _).symm.trans (congrArg SFinite.ofProbability (bodyAt point))

theorem _root_.RePPL.Ch.Defun.Records.square_promote {Δ : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    {body : Syntax.Core.Code (Δ ++ Γ) .sfin result} {body'}
    (bodySquare : records.Square sites body body') :
    records.Square sites (.promote body) (.promote body') := by
  intro region region' included safe
  obtain ⟨bodySafe', bodyAt⟩ := bodySquare region region' included safe.promote_body
  have mass : ∀ point,
      Measure.Measure.IsProbability (meaningOn body' region' bodySafe' point).val := fun point =>
        ⟨(SFinite.map_univ _ _).symm.trans
            ((congrArg (fun law => law.val Measure.Set.univ) (bodyAt point)).trans
              (safe.promote_probability ⟨_, included _ point.property⟩).univ_eq_one)⟩
  refine ⟨Safe.promoteOn bodySafe' mass, fun point => ?_⟩
  apply SFinite.ofProbability_injective
  exact (SFinite.ofProbability_map _ _).trans
    ((congrArg (SFinite.map _)
        (promoteOn_apply body' (Safe.promoteOn bodySafe' mass) bodySafe' point)).trans
      ((bodyAt point).trans (promoteOn_apply body safe safe.promote_body _).symm))

theorem _root_.RePPL.Ch.Defun.Records.square_fail {Δ : Syntax.Core.Ctx} {result : Syntax.Type.Ty} :
    records.Square sites (Δ := Δ) (.fail (result := result)) .fail :=
  fun _ _ included _ =>
    ⟨Safe.failOn,
      fun point =>
        (congrArg _ (failOn_apply _ point)).trans
          ((SFinite.map_zero _).trans (failOn_apply _ ⟨_, included _ point.property⟩).symm)⟩

theorem _root_.RePPL.Ch.Defun.Records.square_bind {Δ : Syntax.Core.Ctx}
    {first result : Syntax.Type.Ty} {left right : Syntax.Type.Grade}
    {source : Syntax.Core.Code (Δ ++ Γ) left first}
    {body : Syntax.Core.Code ((first :: Δ) ++ Γ) right result} {source' body'}
    (sourceSquare : records.Square sites source source')
    (bodySquare : records.Square sites body body') :
    records.Square sites (.bind source body) (.bind source' body') := by
  intro region region' included safe
  obtain ⟨sourceSafe, continuation, measurable, bodySafe, mass⟩ := bind_safe_witness safe
  obtain ⟨sourceSafe', sourceAt⟩ := sourceSquare region region' included sourceSafe
  obtain ⟨bodySafe', bodyAt⟩ := bodySquare continuation
    (fun input => continuation (records.realizeEnv sites (first :: Δ) input))
    (fun _ member => member) bodySafe
  have measurable' :
      (Space.product region'.space (Types.space (records.ty first))).toMeasurable.Measurable
          (region'.bindRegion fun input =>
            continuation (records.realizeEnv sites (first :: Δ) input)) :=
    Hom.toMeasurable
      (Space.pair
        (Hom.subtypeLift
          (Hom.comp (records.realizeEnv sites Δ) (Hom.comp region'.inclusion (Space.first _ _)))
          region fun pair => included _ pair.1.property)
        (Hom.comp (records.realizeAt sites first)
          (Space.pair
            (Hom.comp (records.globalsOf sites Δ) (Hom.comp region'.inclusion (Space.first _ _)))
            (Space.second _ _))))
      measurable
  have pushed : ∀ point : region'.space.Carrier,
      (Hom.comp (Laws.embed left (Types.space first)) (meaningOn source region sourceSafe))
          ⟨_, included _ point.property⟩ =
        SFinite.map (records.realize sites (records.globalsOf sites Δ point.val) first)
          ((Hom.comp (Laws.embed left (Types.space (records.ty first)))
              (meaningOn source' region' sourceSafe'))
            point) := fun point =>
              (congrArg (Laws.embed left (Types.space first)) (sourceAt point).symm).trans
                (Laws.embed_map left _ _)
  have mass' : ∀ point,
      SFinite.safe
        (Hom.comp (Laws.embed left (Types.space (records.ty first)))
          (meaningOn source' region' sourceSafe'))
        (region'.bindRegion fun input => continuation (records.realizeEnv sites (first :: Δ) input))
        point := by
    intro point
    have sourceMass : SFinite.safe
        (Hom.comp (Laws.embed left (Types.space first)) (meaningOn source region sourceSafe))
        (region.bindRegion continuation) ⟨_, included _ point.property⟩ :=
      mass ⟨_, included _ point.property⟩
    have offMeasurable : (Types.space first).toMeasurable.Measurable (Measure.Set.complement
      (SFinite.regionSection (region.bindRegion continuation) ⟨_, included _ point.property⟩)) :=
      (Types.space first).toMeasurable.complement (SFinite.regionSection_measurable measurable _)
    unfold SFinite.safe at sourceMass ⊢
    rw [pushed point, SFinite.map_val, Measure.Measure.map_apply _ _ _ @offMeasurable] at sourceMass
    exact sourceMass
  have translated : Safe (Syntax.Core.Phrase.bind source' body') region' :=
    bind_safe_on source' body' sourceSafe' _ measurable' bodySafe' mass'
  refine ⟨translated, fun point => ?_⟩
  apply Laws.embed_injective (Syntax.Type.Grade.join left right) (Types.space result)
  refine (Laws.embed_map (Syntax.Type.Grade.join left right) _ _).trans ?_
  rw [bind_glue source' body' translated sourceSafe' measurable' bodySafe' mass' point,
    bind_glue source body safe sourceSafe measurable bodySafe mass ⟨_, included _ point.property⟩]
  unfold SFinite.glue
  rw [SFinite.bindContext_apply _ _ point,
    SFinite.bindContext_apply (parameter := region.space) _ _ ⟨_, included _ point.property⟩]
  apply Simulate.Deterministic.map_of
  apply Simulate.Deterministic.bind (Simulate.Deterministic.of_map (pushed point).symm)
  intro value
  apply Simulate.Deterministic.of_map
  show SFinite.map _ (SFinite.extendZero measurable' _ (point, value)) =
    SFinite.extendZero measurable _
      (⟨_, included _ point.property⟩,
        records.realize sites (records.globalsOf sites Δ point.val) first value)
  by_cases member : continuation (records.realizeEnv sites (first :: Δ) (value, point.val))
  · rw [SFinite.extendZero_inside measurable' _ (point, value) member,
      SFinite.extendZero_inside measurable _
        (⟨_, included _ point.property⟩,
          records.realize sites (records.globalsOf sites Δ point.val) first value)
        member]
    exact (Laws.embed_map right _ _).symm.trans
      (congrArg (Laws.embed right (Types.space result)) (bodyAt ⟨(value, point.val), member⟩))
  · rw [SFinite.extendZero_outside measurable' _ (point, value) member,
      SFinite.extendZero_outside measurable _
        (⟨_, included _ point.property⟩,
          records.realize sites (records.globalsOf sites Δ point.val) first value)
        member,
      SFinite.map_zero]

theorem _root_.RePPL.Ch.Defun.Records.square_stateFix {Δ : Syntax.Core.Ctx}
    {state result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    {initial : Syntax.Core.Val (Δ ++ Γ) state}
    {step : Syntax.Core.Code ((state :: Δ) ++ Γ) grade (.sum state result)}
    {initial' step'}
    (initialSquare : records.Square sites initial initial')
    (stepSquare : records.Square sites step step') :
    records.Square sites (Syntax.Core.Code.stateFix initial step)
      (Syntax.Core.Code.stateFix initial' step') := by
  apply (records.codeSquare_iff sites).mp
  intro region region' included safe
  obtain ⟨initialSafe, invariant, measurable, reached, roots, stepSafe, stays⟩ :=
    Fix.StateLoop.stateFix_held_clipped initial step safe
  obtain ⟨initialSafe', initialAt⟩ := initialSquare region region' included initialSafe
  let invariant' := invariant.pullback (records.realizeEnv sites (state :: Δ)) region'
  have measurable' : invariant'.MeasurableOver invariant'.outer :=
    invariant.pullback_measurableOver_outer (records.realizeEnv sites (state :: Δ))
      (records.realizeEnv sites Δ) (fun _ => rfl) region' measurable
  obtain ⟨stepSafe', stepAt⟩ := (records.codeSquare_iff sites).mpr stepSquare
    invariant invariant' (fun _ member => member.2) stepSafe
  have roots' : ∀ point, invariant' (meaningOn initial' region' initialSafe' point, point.val) := by
    intro point
    refine ⟨point.property, ?_⟩
    rw [records.realizeEnv_cons]
    exact (congrArg (fun value => invariant (value, records.realizeEnv sites Δ point.val))
      (initialAt point)).mpr (roots ⟨records.realizeEnv sites Δ point.val, included _ point.property⟩)
  have stays' : ∀ point, SFinite.safe
      (Hom.comp (Laws.embed grade _) (meaningOn step' invariant' stepSafe'))
      (invariant'.continues (ty := records.ty result)) point := by
    intro point
    let sourcePoint : invariant.space.Carrier :=
      ⟨records.realizeEnv sites (state :: Δ) point.val, point.property.2⟩
    let decode := records.realize sites (records.globalsOf sites (state :: Δ) point.val) (.sum state result)
    let outside := Measure.Set.complement (SFinite.regionSection (invariant.continues (ty := result)) sourcePoint)
    have outsideEscape : outside = SFinite.escape (Types.space result) (invariant.states sourcePoint.val.2) := by
      funext outcome
      cases outcome with
      | inl next => rfl
      | inr done => exact propext ⟨fun excluded => excluded trivial, False.elim⟩
    have outsideMeasurable : (Types.space (.sum state result)).toMeasurable.Measurable outside := by
      rw [outsideEscape]
      change (Space.sum (Types.space state) (Types.space result)).toMeasurable.Measurable _
      rw [Space.toMeasurable_sum]
      exact ⟨(Types.space state).toMeasurable.complement
          (invariant.states_measurable measurable sourcePoint.val.2),
        (Types.space result).toMeasurable.empty⟩
    have outsideEqual :
        Measure.Set.complement (SFinite.regionSection (invariant'.continues (ty := records.ty result)) point) =
          Measure.Set.preimage decode outside := by
      funext outcome
      cases outcome with
      | inl next =>
          simp only [SFinite.regionSection, Measure.Set.complement, Measure.Set.preimage,
            Safe.Invariant.continues, invariant', Safe.Invariant.pullback, outside, sourcePoint, decode,
            records.realize_inl, records.realizeEnv_cons, records.globalsOf_cons]
          exact propext ⟨fun excluded member => excluded ⟨point.property.1, member⟩,
            fun excluded member => excluded member.2⟩
      | inr done =>
          simp only [SFinite.regionSection, Measure.Set.complement, Measure.Set.preimage,
            Safe.Invariant.continues, outside, sourcePoint, decode, records.realize_inr]
          rfl
    have mapped := congrArg (fun law : SFinite.Law (Types.space (.sum state result)) => law.val outside)
      (Simulate.Deterministic.map_of (stepAt point))
    rw [SFinite.map_val, Measure.Measure.map_apply _ _ _ @outsideMeasurable] at mapped
    unfold SFinite.safe
    rw [outsideEqual]
    exact mapped.trans (stays sourcePoint)
  let translated := Fix.StateLoop.stateFix_safe initial' step' initialSafe' invariant' measurable' roots' stepSafe' stays'
  refine ⟨translated, fun point => ?_⟩
  let sourcePoint : region.space.Carrier :=
    ⟨records.realizeEnv sites Δ point.val, included _ point.property⟩
  let realizeState := records.realize sites (records.globalsOf sites Δ point.val) state
  let realizeResult := records.realize sites (records.globalsOf sites Δ point.val) result
  have stepSimulation : ∀ current current', current = realizeState current' →
      Simulate.Deterministic.Square (Space.sumMap realizeState realizeResult)
        (Fix.StateLoop.stateStep step measurable stepSafe sourcePoint.val current)
        (Fix.StateLoop.stateStep step' measurable' stepSafe' point.val current') := by
    intro current current' related Observed continuation continuation' paired
    subst current
    by_cases member : invariant (realizeState current', sourcePoint.val)
    · have member' : invariant' (current', point.val) := by
        refine ⟨point.property, ?_⟩
        rw [records.realizeEnv_cons]
        exact member
      rw [Fix.StateLoop.stateStep_apply step measurable stepSafe _ _ member,
        Fix.StateLoop.stateStep_apply step' measurable' stepSafe' _ _ member']
      have codePair : Simulate.Related Simulate.Observation.equal
          (SFinite.unit Simulate.Deterministic.Hidden) (Simulate.World.trivial Simulate.Deterministic.Hidden)
          (Simulate.Realizes (Simulate.Deterministic.value
            (records.realize sites (records.globalsOf sites Δ point.val) (.sum state result))))
          () continuation continuation' := by
        rw [records.realize_sum_hom]
        exact paired
      exact stepAt ⟨(current', point.val), member'⟩ continuation continuation' codePair
    · have nonmember' : ¬invariant' (current', point.val) := by
        intro inside
        apply member
        exact inside.2
      rw [Fix.StateLoop.stateStep_outside step measurable stepSafe _ _ member,
        Fix.StateLoop.stateStep_outside step' measurable' stepSafe' _ _ nonmember']
      exact Simulate.Deterministic.of_map (SFinite.map_zero _) continuation continuation' paired
  change Simulate.Deterministic.Square realizeResult
    (meaningOn (Syntax.Core.Code.stateFix initial step) region safe sourcePoint)
    (meaningOn (Syntax.Core.Code.stateFix initial' step') region' translated point)
  rw [Fix.StateLoop.stateFix_get_stateStep initial step safe initialSafe invariant measurable roots stepSafe stays sourcePoint,
    Fix.StateLoop.stateFix_get_stateStep initial' step' translated initialSafe' invariant' measurable' roots' stepSafe' stays' point]
  intro Observed continuation continuation' paired
  exact Simulate.Deterministic.stateFix realizeState realizeResult _ _ stepSimulation
    (initialAt point).symm continuation continuation' paired

theorem _root_.RePPL.Ch.Defun.Records.square_foldM {Δ : Syntax.Core.Ctx}
    {element state : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    {initial : Syntax.Core.Code (Δ ++ Γ) grade state}
    {step : Syntax.Core.Code ((element :: state :: Δ) ++ Γ) grade state}
    {rows : Syntax.Core.Val (Δ ++ Γ) (.list element)} {initial' step' rows'}
    (initialSquare : records.Square sites initial initial')
    (stepSquare : records.Square sites step step')
    (rowsSquare : records.Square sites rows rows') :
    records.Square sites (.foldM initial step rows) (.foldM initial' step' rows') := by
  apply (records.codeSquare_iff sites).mp
  intro region region' included safe
  obtain ⟨initialSafe', initialAt⟩ := (records.codeSquare_iff sites).mpr initialSquare
    region region' included safe.foldM_initial
  obtain ⟨rowsSafe', rowsAt⟩ := rowsSquare region region' included safe.foldM_rows
  obtain ⟨stepSafe', stepAgrees⟩ := (records.codeSquare_iff sites).mpr stepSquare
    ((region.extend state).extend element)
    ((region'.extend (records.ty state)).extend (records.ty element))
    (fun input member => included input.2.2 member) safe.foldM_step
  let translated := Safe.foldM initialSafe' stepSafe' rowsSafe'
  refine ⟨translated, fun point => ?_⟩
  let sourcePoint : region.space.Carrier := ⟨records.realizeEnv sites Δ point.val, included _ point.property⟩
  let realizeRow := records.realize sites (records.globalsOf sites Δ point.val) element
  let realizeState := records.realize sites (records.globalsOf sites Δ point.val) state
  let sourceStep := Hom.comp (meaningOn step _ safe.foldM_step) (region.foldMap state element)
  let targetStep := Hom.comp (meaningOn step' _ stepSafe')
    (region'.foldMap (records.ty state) (records.ty element))
  let ys := FirstOrder.List.decode (meaningOn rows' region' rowsSafe' point)
  let rowAt := fun row => Hom.constant Simulate.Deterministic.Hidden (Types.space element) (realizeRow row)
  let stepAt : Hom (Space.product Simulate.Deterministic.Hidden
      (Space.product (Types.space element) (Types.space state))) (SFinite.object (Types.space state)) :=
    Hom.comp (Laws.embed grade _)
      (Hom.comp sourceStep
        (Space.pair (Hom.comp (Space.first _ _) (Space.second _ _))
          (Space.pair (Hom.comp (Space.second _ _) (Space.second _ _)) (Hom.constant _ _ sourcePoint))))
  let decorate : Hom (Types.space (records.ty state))
      (Space.product (Types.space (records.ty state)) Simulate.Deterministic.Hidden) :=
    Space.pair (Hom.identity _) (Hom.constant _ _ ())
  let stepAt' : (Types.space (records.ty element)).Carrier →
      Hom (Space.product (Types.space (records.ty state)) Simulate.Deterministic.Hidden)
        (SFinite.object (Space.product (Types.space (records.ty state)) Simulate.Deterministic.Hidden)) := fun row =>
    Hom.comp (SFinite.map decorate)
      (Hom.comp (Laws.embed grade _)
        (Hom.comp targetStep
          (Space.pair (Hom.constant _ _ row)
            (Space.pair (Space.first _ _) (Hom.constant _ _ point)))))
  have sourceRest : ∀ (rest : List (Types.space (records.ty element)).Carrier)
      (current : (Types.space state).Carrier),
      Simulate.foldSource stepAt (rest.map rowAt) ((), current) =
        Semantics.foldRest grade sourceStep sourcePoint (rest.map realizeRow) current := by
    intro rest
    induction rest with
    | nil => intro current; rfl
    | cons row rest holds =>
        intro current
        rw [List.map_cons, Simulate.foldSource, SFinite.bindContext_apply]
        change SFinite.bind _ _ = SFinite.bind _ _
        exact SFinite.bind_congr rfl holds
  have targetRest : ∀ (rest : List (Types.space (records.ty element)).Carrier)
      (current : (Types.space (records.ty state)).Carrier)
      (hidden : Simulate.Deterministic.Hidden.Carrier),
      Simulate.foldTarget stepAt' rest (current, hidden) =
        SFinite.map decorate (Semantics.foldRest grade targetStep point rest current) := by
    intro rest
    induction rest with
    | nil =>
        intro current hidden
        cases hidden
        exact (SFinite.map_pure decorate current).symm
    | cons row rest holds =>
        intro current hidden
        rw [Simulate.foldTarget]
        change SFinite.bind (SFinite.map decorate _) _ = SFinite.map decorate (SFinite.bind _ _)
        rw [SFinite.bind_map, SFinite.map_bind]
        exact SFinite.bind_congr rfl fun next => holds next ()
  have relatedRows : Simulate.RowsRelated
      (fun row row' => row = rowAt row') (ys.map rowAt) ys := by
    induction ys with
    | nil => exact .nil
    | cons row rest holds => exact .cons rfl holds
  have stepSimulation : ∀ row row' current current' hidden,
      (Simulate.World.trivial Simulate.Deterministic.Hidden).le () hidden →
      row = rowAt row' → Simulate.Realizes (Simulate.Deterministic.value realizeState) current current' hidden →
      Simulate.Square Simulate.Observation.equal (SFinite.unit Simulate.Deterministic.Hidden)
        (Simulate.World.trivial Simulate.Deterministic.Hidden)
        (Simulate.Realizes (Simulate.Deterministic.value realizeState))
        (Hom.comp stepAt (Space.pair (Hom.identity _) (Space.pair row current)))
        (Hom.comp (stepAt' row') (Space.pairLeft _ _ current')) hidden := by
    intro row row' current current' hidden _ sameRow sameState
    subst sameRow sameState
    cases hidden
    exact stepAgrees ⟨(row', (current', point.val)), point.property⟩
  rw [foldMOn_apply initial step rows safe sourcePoint,
    foldMOn_apply initial' step' rows' translated point,
    Semantics.foldM_embed_at, Semantics.foldM_embed_at]
  have sourceRows : FirstOrder.List.decode (meaningOn rows region safe.foldM_rows sourcePoint) =
      ys.map realizeRow := by
    rw [← rowsAt point]
    exact records.decode_realize_list sites _ _
  rw [sourceRows]
  apply Simulate.Deterministic.bind (initialAt point)
  intro current'
  have simulated : Simulate.Square Simulate.Observation.equal
      (SFinite.unit Simulate.Deterministic.Hidden) (Simulate.World.trivial Simulate.Deterministic.Hidden)
      (Simulate.Realizes (Simulate.Deterministic.value realizeState))
      (Hom.comp (Simulate.foldSource stepAt (ys.map rowAt))
        (Space.pair (Hom.identity Simulate.Deterministic.Hidden)
          (Hom.constant Simulate.Deterministic.Hidden (Types.space state) (realizeState current'))))
      (Hom.comp (Simulate.foldTarget stepAt' ys) (Space.pairLeft _ _ current')) () :=
    Simulate.Square.foldM stepSimulation relatedRows () True.intro (Hom.ext fun _ => rfl)
  intro Observed continuation continuation' related
  have sourceSame : Hom.comp (Simulate.foldSource stepAt (ys.map rowAt))
      (Space.pair (Hom.identity Simulate.Deterministic.Hidden)
          (Hom.constant Simulate.Deterministic.Hidden (Types.space state) (realizeState current'))) =
      Simulate.Deterministic.source
        (Semantics.foldRest grade sourceStep sourcePoint (ys.map realizeRow) (realizeState current')) := by
    apply Hom.ext
    intro hidden
    cases hidden
    exact sourceRest ys _
  have targetSame : Hom.comp (Simulate.foldTarget stepAt' ys) (Space.pairLeft _ _ current') =
      Simulate.Deterministic.target (Semantics.foldRest grade targetStep point ys current') := by
    apply Hom.ext
    intro hidden
    exact targetRest ys current' hidden
  rw [← sourceSame, ← targetSame]
  exact simulated continuation continuation' related

/-- `normalizeOk` is safe where its body is. Realization pushes the body's law
forward, which keeps the normalizer's class and pushes its normalized law
forward (`HigherOrder.normalizeTotal_map_at`), so the projections agree at each
class. -/
theorem _root_.RePPL.Ch.Defun.Records.square_normalizeOk {Δ : Syntax.Core.Ctx}
    {result : Syntax.Type.Ty} {body : Syntax.Core.Code (Δ ++ Γ) .sfin result} {body'}
    (bodySquare : records.Square sites body body') :
    records.Square sites (Syntax.Core.Code.normalizeOk body)
      (Syntax.Core.Code.normalizeOk body') := by
  intro region region' included safe
  obtain ⟨totalSafe, -⟩ := bind_safe_witness
    (show Safe (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.normalizeTotal body)
        (Syntax.Core.Phrase.sumCases (Syntax.Core.Phrase.var (Syntax.Core.Var.head (context := Δ ++ Γ)))
          (Syntax.Core.Phrase.lift (Syntax.Core.Phrase.force (Syntax.Core.Phrase.var Syntax.Core.Var.head))) (Syntax.Core.Phrase.fail (result := result))))
      region from safe)
  have bodySafe : Safe body region := totalSafe.normalizeTotal_body
  obtain ⟨bodySafe', bodyAt⟩ := bodySquare region region' included bodySafe
  refine ⟨Safe.normalizeOk bodySafe', fun point => ?_⟩
  have classes := Normalize.normalizeTotal_map_at
    (records.realize sites (records.globalsOf sites Δ point.val) result)
    (meaningOn body region bodySafe) (meaningOn body' region' bodySafe') (bodyAt point).symm
  show Laws.map .sfin (records.realize sites (records.globalsOf sites Δ point.val) result)
      (meaningOn (Syntax.Core.Code.normalizeOk body') region' (Safe.normalizeOk bodySafe') point) =
    meaningOn (Syntax.Core.Code.normalizeOk body) region safe ⟨_, included _ point.property⟩
  rw [Normalize.normalizeOk_embed body' (Safe.normalizeOk bodySafe') bodySafe' point,
    Normalize.normalizeOk_embed body safe bodySafe ⟨_, included _ point.property⟩, classes]
  cases SFinite.normalizeTotal (meaningOn body' region' bodySafe') point with
  | inl law =>
      exact (SFinite.ofProbability_map
        (records.realize sites (records.globalsOf sites Δ point.val) result) law).symm
  | inr _ =>
      exact SFinite.map_zero (records.realize sites (records.globalsOf sites Δ point.val) result)

theorem _root_.RePPL.Ch.Defun.Records.square_sumCases {Δ : Syntax.Core.Ctx}
    {left right result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    {scrutinee : Syntax.Core.Val (Δ ++ Γ) (.sum left right)}
    {first : Syntax.Core.Code ((left :: Δ) ++ Γ) grade result}
    {second : Syntax.Core.Code ((right :: Δ) ++ Γ) grade result} {scrutinee' first' second'}
    (scrutineeSquare : records.Square sites scrutinee scrutinee')
    (firstSquare : records.Square sites first first')
    (secondSquare : records.Square sites second second') :
    records.Square sites (.sumCases scrutinee first second)
      (.sumCases scrutinee' first' second') := by
  intro region region' included safe
  have scrutineeSafe := safe.sumCases_scrutinee
  obtain ⟨scrutineeSafe', scrutineeAt⟩ := scrutineeSquare region region' included scrutineeSafe
  obtain ⟨firstSafe', firstAt⟩ := firstSquare _ _
    (records.leftCases_included sites included scrutineeAt) safe.sumCases_first
  obtain ⟨secondSafe', secondAt⟩ := secondSquare _ _
    (records.rightCases_included sites included scrutineeAt) safe.sumCases_second
  refine ⟨Safe.sumCases scrutineeSafe' firstSafe' secondSafe', fun point => ?_⟩
  cases tagged : meaningOn scrutinee' region' scrutineeSafe' point with
  | inl value =>
      have sourceTagged : meaningOn scrutinee region scrutineeSafe ⟨_, included _ point.property⟩ =
          .inl (records.realize sites (records.globalsOf sites Δ point.val) left value) :=
        (scrutineeAt point).symm.trans
          ((congrArg (records.realize sites _ (.sum left right)) tagged).trans
            (records.realize_inl sites _ _))
      exact (congrArg
          (Laws.map grade (records.realize sites (records.globalsOf sites Δ point.val) result))
          (sumCasesOn_left scrutinee' first' second' _ scrutineeSafe' firstSafe' point
            tagged)).trans
        ((firstAt ⟨(value, point.val), point.property, tagged⟩).trans (sumCasesOn_left scrutinee
          first second safe scrutineeSafe safe.sumCases_first _ sourceTagged).symm)
  | inr value =>
      have sourceTagged : meaningOn scrutinee region scrutineeSafe ⟨_, included _ point.property⟩ =
          .inr (records.realize sites (records.globalsOf sites Δ point.val) right value) :=
        (scrutineeAt point).symm.trans
          ((congrArg (records.realize sites _ (.sum left right)) tagged).trans
            (records.realize_inr sites _ _))
      exact (congrArg
          (Laws.map grade (records.realize sites (records.globalsOf sites Δ point.val) result))
          (sumCasesOn_right scrutinee' first' second' _ scrutineeSafe' secondSafe' point
            tagged)).trans
        ((secondAt ⟨(value, point.val), point.property, tagged⟩).trans (sumCasesOn_right scrutinee
          first second safe scrutineeSafe safe.sumCases_second _ sourceTagged).symm)

/-! ### Closures -/

theorem _root_.RePPL.Ch.Defun.Records.square_beta {Δ : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    {source reduced : Syntax.Core.Val (Δ ++ Γ) ty} {target}
    (found : Translate.beta? source = some reduced)
    (reducedSquare : records.Square sites reduced target) : records.Square sites source target := by
  intro region region' included safe
  obtain ⟨reducedSafe, same⟩ := betaStep_lawRefines (Translate.beta?_step source reduced found) region safe
  obtain ⟨translated, agrees⟩ := reducedSquare region region' included reducedSafe
  refine ⟨translated, fun point => (agrees point).trans ?_⟩
  exact congrArg (fun morphism => morphism ⟨_, included _ point.property⟩) same

theorem _root_.RePPL.Ch.Defun.Records.square_letLam {Δ : Syntax.Core.Ctx}
    {argument result : Syntax.Type.Ty} {body : Syntax.Core.Val ((argument :: Δ) ++ Γ) result}
    {value : Syntax.Core.Val (Δ ++ Γ) argument} {body' value'}
    (bodySquare : records.Square sites body body')
    (valueSquare : records.Square sites value value') :
    records.Square sites (.app (.lam body) value) (.app (.lam body') value') := by
  intro region region' included safe
  have functionSafe := safe.app_function
  obtain ⟨bodySafe', bodyAt⟩ := bodySquare (region.extend argument)
    (region'.extend (records.ty argument)) (fun input member => included input.2 member)
    functionSafe.lam_body
  obtain ⟨valueSafe', valueAt⟩ := valueSquare region region' included safe.app_argument
  refine ⟨Safe.app (Safe.lamOn bodySafe') valueSafe', fun point => ?_⟩
  refine (congrArg (records.realize sites (records.globalsOf sites Δ point.val) result)
      ((appOn_apply _ _ _ (Safe.lamOn bodySafe') valueSafe' point).trans
        (lamOn_apply _ _ bodySafe' point _))).trans
    ?_
  refine (bodyAt ⟨(meaningOn value' region' valueSafe' point, point.val), point.property⟩).trans ?_
  refine (congrArg
      (fun position =>
        meaningOn body (region.extend argument) functionSafe.lam_body
          ⟨(position, records.realizeEnv sites Δ point.val), included _ point.property⟩)
      (valueAt point)).trans
    ?_
  exact ((appOn_apply _ _ safe functionSafe safe.app_argument _).trans
    (lamOn_apply _ _ functionSafe.lam_body _ _)).symm

theorem _root_.RePPL.Ch.Defun.Records.square_lamSite {Δ : Syntax.Core.Ctx}
    {argument result : Syntax.Type.Ty} {layout : Records.Layout}
    (located : records.layout (.arrow argument result) = some layout) (path : layout.Path)
    (captures : Translate.Captures Δ path.captures)
    {body : Syntax.Core.Val ((argument :: Δ) ++ Γ) result}
    (strengthened : body =
      (sites.source (.arrow argument result) located path).rename
        (Syntax.Binding.Renaming.lift (captures.toRenaming Γ))) :
    records.Square sites (.lam body)
      (records.inject located path (records.payload Γ captures)) := by
  subst strengthened
  intro region region' included safe
  have payloadSafe : Safe (records.payload Γ captures) region' := records.safe_payload captures
  refine ⟨records.safe_inject located path payloadSafe, fun point => ?_⟩
  have total := sites.safe _ located path
  have renamed := Safe.rename _ (Syntax.Binding.Renaming.lift (captures.toRenaming Γ)) total
  show records.realize sites (records.globalsOf sites Δ point.val) (.arrow argument result)
      (meaningOn (records.inject located path (records.payload Γ captures)) region' _ point) = _
  rw [records.realize_arrow sites, records.closureAt_inject sites _ located path _ _ payloadSafe,
    meaningOn_eq_meaning _ (records.safe_payload captures) payloadSafe point]
  apply Hom.ext
  intro argumentValue
  exact (rename_at _ total _ renamed (argumentValue, records.realizeEnv sites Δ point.val)
      (argumentValue,
        Realize.appendEnv Γ path.captures
          (Realize.realizeCapturesAt records.ty path.captures
              (fun ty _ => records.realizeAt sites ty)
              (records.globalsOf sites Δ point.val,
                meaning (records.payload Γ captures) (records.safe_payload captures) point.val),
            records.globalsOf sites Δ point.val))
      fun boundVar => by
        cases boundVar with
        | head => rfl
        | tail boundVar =>
            exact records.lookup_renaming sites (records.globalsOf sites Δ point.val) point.val
              captures boundVar).symm.trans
    ((meaningOn_eq_meaning _ renamed safe.lam_body
        ⟨(argumentValue, records.realizeEnv sites Δ point.val),
          included _ point.property⟩).symm.trans
      (lamOn_apply _ safe safe.lam_body ⟨_, included _ point.property⟩ argumentValue).symm)

theorem _root_.RePPL.Ch.Defun.Records.square_thunkSite {Δ : Syntax.Core.Ctx}
    {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty} {layout : Records.Layout}
    (located : records.layout (.thunk grade result) = some layout) (path : layout.Path)
    (captures : Translate.Captures Δ path.captures) {body : Syntax.Core.Code (Δ ++ Γ) grade result}
    (strengthened : body =
      (sites.source (.thunk grade result) located path).rename (captures.toRenaming Γ)) :
    records.Square sites (.thunk body)
      (records.inject located path (records.payload Γ captures)) := by
  subst strengthened
  intro region region' included safe
  have payloadSafe : Safe (records.payload Γ captures) region' := records.safe_payload captures
  refine ⟨records.safe_inject located path payloadSafe, fun point => ?_⟩
  have total := sites.safe _ located path
  have renamed := Safe.rename _ (captures.toRenaming Γ) total
  show records.realize sites (records.globalsOf sites Δ point.val) (.thunk grade result)
      (meaningOn (records.inject located path (records.payload Γ captures)) region' _ point) = _
  rw [records.realize_thunk sites, records.closureAt_inject sites _ located path _ _ payloadSafe,
    meaningOn_eq_meaning _ (records.safe_payload captures) payloadSafe point]
  exact (rename_at _ total _ renamed (records.realizeEnv sites Δ point.val)
      (Realize.appendEnv Γ path.captures
        (Realize.realizeCapturesAt records.ty path.captures (fun ty _ => records.realizeAt sites ty)
            (records.globalsOf sites Δ point.val,
              meaning (records.payload Γ captures) (records.safe_payload captures) point.val),
          records.globalsOf sites Δ point.val))
      fun boundVar =>
        records.lookup_renaming sites (records.globalsOf sites Δ point.val) point.val captures
          boundVar).symm.trans
    ((meaningOn_eq_meaning _ renamed safe.thunk_body
        ⟨records.realizeEnv sites Δ point.val, included _ point.property⟩).symm.trans
      (thunkOn_apply _ safe safe.thunk_body ⟨_, included _ point.property⟩).symm)

theorem _root_.RePPL.Ch.Defun.Records.square_appDispatch {Δ : Syntax.Core.Ctx}
    {argument result : Syntax.Type.Ty} {layout : Records.Layout}
    (located : records.layout (.arrow argument result) = some layout)
    {function : Syntax.Core.Val (Δ ++ Γ) (.arrow argument result)}
    {value : Syntax.Core.Val (Δ ++ Γ) argument} {function' value'}
    (functionSquare : records.Square sites function function')
    (valueSquare : records.Square sites value value')
    (siteSquares : ∀ path : layout.Path,
      records.Square sites (Δ := Records.Key.parameters (.arrow argument result) ++ path.captures)
        (sites.source (.arrow argument result) located path)
        (sites.target (.arrow argument result) located path)) :
    records.Square sites (.app function value) (records.apply sites located function' value') := by
  intro region region' included safe
  obtain ⟨functionSafe', functionAt⟩ := functionSquare region region' included safe.app_function
  obtain ⟨valueSafe', valueAt⟩ := valueSquare region region' included safe.app_argument
  have targets : ∀ path : layout.Path,
      Safe (sites.target (.arrow argument result) located path) Measure.Set.univ := fun path =>
        (siteSquares path Measure.Set.univ Measure.Set.univ (fun _ _ => trivial)
            (sites.safe _ located path)).elim
          fun translated _ => translated
  have weakens := fun path : layout.Path =>
    weaken_safe value' (bound := Records.tuple (path.captures.map records.ty))
      (extended := region'.extend (Records.tuple (path.captures.map records.ty)))
      (fun _ member => member) valueSafe'
  have images : ∀ (path : layout.Path) {ty : Syntax.Type.Ty}
      (boundVar : Syntax.Core.Var (records.ctx ((argument :: path.captures) ++ Γ)) ty),
      Safe (records.callSubst (Δ := Δ) path.captures value' boundVar)
        (region'.extend (Records.tuple (path.captures.map records.ty))) := fun path =>
          consSubst_safe ((weakens path).elim fun weakened _ => weakened)
            (records.payloadSubst_safe (Γ := Γ) (records.callGlobals Δ _)
              (region := region'.extend (Records.tuple (path.captures.map records.ty)))
              path.captures (payload := .var .head) (Safe.var _))
  have placings := fun path : layout.Path =>
    subst_on (sites.target (.arrow argument result) located path) (targets path)
      (records.callSubst path.captures value') (images path)
  have branches : ∀ path : layout.Path,
      Safe
        ((sites.target (.arrow argument result) located path).subst
          (records.callSubst path.captures value'))
        (region'.extend (Records.tuple (path.captures.map records.ty))) := fun path =>
          (placings path).elim fun substituted _ => substituted
  obtain ⟨translated, translatedAt⟩ := Records.Layout.valueCases_safe records.ty layout
    (Translate.castVal (records.record_some located) function')
    (fun path => (sites.target (.arrow argument result) located path).subst
      (records.callSubst path.captures value'))
    (Semantics.safe_castVal _ functionSafe') branches
  refine ⟨translated, fun point => ?_⟩
  obtain ⟨path, payload, selected⟩ := Records.Layout.exists_embed records.ty layout
    (Realize.castHom (records.record_some located) (meaningOn function' region' functionSafe' point))
  obtain ⟨_, weakenedAt⟩ := weakens path
  have dispatched := translatedAt path point payload
    ((Semantics.meaningOn_castVal _ function' functionSafe' (Semantics.safe_castVal _ functionSafe')
        point).trans
      selected)
  have placed : meaningOn
        ((sites.target (.arrow argument result) located path).subst
          (records.callSubst path.captures value'))
        (region'.extend _) (branches path) ⟨(payload, point.val), point.property⟩ =
      meaning (sites.target (.arrow argument result) located path) (targets path)
        (meaningOn value' region' valueSafe' point,
          records.payloadEnv path.captures payload (records.suffix (Γ := Γ) Δ point.val)) :=
    (placings path).elim fun _ equal => equal _ _ fun boundVar => by
      cases boundVar with
      | head => exact weakenedAt ⟨(payload, point.val), point.property⟩
      | tail boundVar =>
          exact (records.meaningOn_payloadSubst (records.callGlobals Δ _)
              (region := region'.extend (Records.tuple (path.captures.map records.ty)))
              (records.suffix (Γ := Γ) Δ point.val) ⟨(payload, point.val), point.property⟩
              (fun other => records.lookup_translatedGlobal Δ other point.val) path.captures
              (.var .head) (Safe.var _) boundVar _).trans
            (congrArg
              (fun read =>
                lookup boundVar
                  (records.payloadEnv path.captures read (records.suffix (Γ := Γ) Δ point.val)))
              (varOn_apply _ _ _))
  have siteEq : records.realize sites
        (records.globalsOf sites (argument :: path.captures)
          (meaningOn value' region' valueSafe' point,
            records.payloadEnv path.captures payload (records.suffix (Γ := Γ) Δ point.val)))
        result
        (meaning (sites.target (.arrow argument result) located path) (targets path)
          (meaningOn value' region' valueSafe' point,
            records.payloadEnv path.captures payload (records.suffix (Γ := Γ) Δ point.val))) =
      meaning (sites.source (.arrow argument result) located path)
        (sites.safe _ located path)
        (records.realizeEnv sites (argument :: path.captures)
          (meaningOn value' region' valueSafe' point,
            records.payloadEnv path.captures payload (records.suffix (Γ := Γ) Δ point.val))) :=
    (siteSquares path Measure.Set.univ Measure.Set.univ (fun _ _ => trivial)
        (sites.safe _ located path)).elim
      fun _ agrees => by
        simp only [meaning_apply]
        exact agrees ⟨_, trivial⟩
  have globalsSame : records.globalsOf sites (argument :: path.captures)
        (meaningOn value' region' valueSafe' point,
          records.payloadEnv path.captures payload (records.suffix (Γ := Γ) Δ point.val)) =
      records.globalsOf sites Δ point.val :=
    congrArg (fun context => records.realizeGlobals Γ sites.globals context)
      (records.suffix_payloadEnv path.captures payload (records.suffix (Γ := Γ) Δ point.val))
  have functionRecord : meaningOn function' region' functionSafe' point =
      Realize.castHom (records.record_some located).symm
        (Records.Layout.embed records.ty path payload) :=
    (Semantics.castHom_apply_symm (records.record_some located).symm _).symm.trans
      (congrArg (Realize.castHom (records.record_some located).symm) selected)
  have functionEq : meaningOn function region safe.app_function ⟨_, included _ point.property⟩ =
      records.siteAt sites (.arrow argument result) located path
        (Realize.realizeCapturesAt records.ty path.captures fun ty _ => records.realizeAt sites ty)
        (records.globalsOf sites Δ point.val, payload) :=
    (functionAt point).symm.trans ((records.realize_arrow sites _ argument result _).trans
      ((congrArg
          (fun record =>
            records.closureAt sites (.arrow argument result)
              (fun ty _ => records.realizeAt sites ty)
              (records.globalsOf sites Δ point.val, record))
          functionRecord).trans
        (records.closureAt_embed sites _ (.arrow argument result) located path _ payload)))
  calc
    records.realize sites (records.globalsOf sites Δ point.val) result
        (meaningOn (records.apply sites located function' value') region' translated point) =
      records.realize sites (records.globalsOf sites Δ point.val) result
        (meaning (sites.target (.arrow argument result) located path) (targets path)
          (meaningOn value' region' valueSafe' point,
            records.payloadEnv path.captures payload (records.suffix (Γ := Γ) Δ point.val))) :=
      congrArg _ (dispatched.trans placed)
    _ = meaning (sites.source (.arrow argument result) located path)
        (sites.safe _ located path)
        (records.realizeEnv sites (argument :: path.captures)
          (meaningOn value' region' valueSafe' point,
            records.payloadEnv path.captures payload (records.suffix (Γ := Γ) Δ point.val))) := by
      rw [← globalsSame]
      exact siteEq
    _ = (meaningOn function region safe.app_function ⟨_, included _ point.property⟩)
        (meaningOn value region safe.app_argument ⟨_, included _ point.property⟩) := by
      rw [records.realizeEnv_argument_payload sites, functionEq, ← valueAt point]
      rfl
    _ = meaningOn (Syntax.Core.Phrase.app function value) region safe
        ⟨_, included _ point.property⟩ :=
      (appOn_apply _ _ safe safe.app_function safe.app_argument _).symm

theorem _root_.RePPL.Ch.Defun.Records.square_forceDispatch {Δ : Syntax.Core.Ctx}
    {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty} {layout : Records.Layout}
    (located : records.layout (.thunk grade result) = some layout)
    {value : Syntax.Core.Val (Δ ++ Γ) (.thunk grade result)} {value'}
    (valueSquare : records.Square sites value value')
    (siteSquares : ∀ path : layout.Path,
      records.Square sites (Δ := Records.Key.parameters (.thunk grade result) ++ path.captures)
        (sites.source (.thunk grade result) located path)
        (sites.target (.thunk grade result) located path)) :
    records.Square sites (.force value) (records.force sites located value') := by
  intro region region' included safe
  obtain ⟨valueSafe', valueAt⟩ := valueSquare region region' included safe.force_child
  have targets : ∀ path : layout.Path,
      Safe (sites.target (.thunk grade result) located path) Measure.Set.univ := fun path =>
        (siteSquares path Measure.Set.univ Measure.Set.univ (fun _ _ => trivial)
            (sites.safe _ located path)).elim
          fun translated _ => translated
  have placings := fun path : layout.Path =>
    subst_on (sites.target (.thunk grade result) located path) (targets path)
      (records.forceSubst (Γ := Γ) (Δ := Δ) path.captures)
      (region := region'.extend (Records.tuple (path.captures.map records.ty)))
      (records.payloadSubst_safe (Γ := Γ) (records.callGlobals Δ _)
        (region := region'.extend (Records.tuple (path.captures.map records.ty))) path.captures
        (payload := .var .head) (Safe.var _))
  have branches : ∀ path : layout.Path,
      Safe
        ((sites.target (.thunk grade result) located path).subst
          (records.forceSubst (Γ := Γ) (Δ := Δ) path.captures))
        (region'.extend (Records.tuple (path.captures.map records.ty))) := fun path =>
          (placings path).elim fun substituted _ => substituted
  obtain ⟨translated, translatedAt⟩ := Records.Layout.codeCases_safe records.ty layout
    (Translate.castVal (records.record_some located) value')
    (fun path => (sites.target (.thunk grade result) located path).subst
      (records.forceSubst (Γ := Γ) (Δ := Δ) path.captures))
    (Semantics.safe_castVal _ valueSafe') branches
  refine ⟨translated, fun point => ?_⟩
  obtain ⟨path, payload, selected⟩ := Records.Layout.exists_embed records.ty layout
    (Realize.castHom (records.record_some located) (meaningOn value' region' valueSafe' point))
  have dispatched := translatedAt path point payload
    ((Semantics.meaningOn_castVal _ value' valueSafe' (Semantics.safe_castVal _ valueSafe')
        point).trans
      selected)
  have placed : meaningOn
        ((sites.target (.thunk grade result) located path).subst
          (records.forceSubst (Γ := Γ) (Δ := Δ) path.captures))
        (region'.extend _) (branches path) ⟨(payload, point.val), point.property⟩ =
      meaning (sites.target (.thunk grade result) located path) (targets path)
        (records.payloadEnv path.captures payload (records.suffix (Γ := Γ) Δ point.val)) :=
    (placings path).elim fun _ equal =>
      equal _ _ fun boundVar =>
        (records.meaningOn_payloadSubst (records.callGlobals Δ _)
            (region := region'.extend (Records.tuple (path.captures.map records.ty)))
            (records.suffix (Γ := Γ) Δ point.val) ⟨(payload, point.val), point.property⟩
            (fun other => records.lookup_translatedGlobal Δ other point.val) path.captures
            (.var .head) (Safe.var _) boundVar _).trans
          (congrArg
            (fun read =>
              lookup boundVar
                (records.payloadEnv path.captures read (records.suffix (Γ := Γ) Δ point.val)))
            (varOn_apply _ _ _))
  have siteEq : Laws.map grade
        (records.realize sites
          (records.globalsOf sites path.captures
            (records.payloadEnv path.captures payload (records.suffix (Γ := Γ) Δ point.val)))
          result)
        (meaning (sites.target (.thunk grade result) located path) (targets path)
          (records.payloadEnv path.captures payload (records.suffix (Γ := Γ) Δ point.val))) =
      meaning (sites.source (.thunk grade result) located path)
        (sites.safe _ located path)
        (records.realizeEnv sites path.captures
          (records.payloadEnv path.captures payload (records.suffix (Γ := Γ) Δ point.val))) :=
    (siteSquares path Measure.Set.univ Measure.Set.univ (fun _ _ => trivial)
        (sites.safe _ located path)).elim
      fun _ agrees => by
        simp only [meaning_apply]
        exact agrees ⟨_, trivial⟩
  have globalsSame : records.globalsOf sites path.captures
        (records.payloadEnv path.captures payload (records.suffix (Γ := Γ) Δ point.val)) =
      records.globalsOf sites Δ point.val :=
    congrArg (fun context => records.realizeGlobals Γ sites.globals context)
      (records.suffix_payloadEnv path.captures payload (records.suffix (Γ := Γ) Δ point.val))
  have valueRecord : meaningOn value' region' valueSafe' point =
      Realize.castHom (records.record_some located).symm
        (Records.Layout.embed records.ty path payload) :=
    (Semantics.castHom_apply_symm (records.record_some located).symm _).symm.trans
      (congrArg (Realize.castHom (records.record_some located).symm) selected)
  have valueEq : meaningOn value region safe.force_child ⟨_, included _ point.property⟩ =
      records.siteAt sites (.thunk grade result) located path
        (Realize.realizeCapturesAt records.ty path.captures fun ty _ => records.realizeAt sites ty)
        (records.globalsOf sites Δ point.val, payload) :=
    (valueAt point).symm.trans ((records.realize_thunk sites _ grade result _).trans
      ((congrArg
          (fun record =>
            records.closureAt sites (.thunk grade result) (fun ty _ => records.realizeAt sites ty)
              (records.globalsOf sites Δ point.val, record))
          valueRecord).trans
        (records.closureAt_embed sites _ (.thunk grade result) located path _ payload)))
  calc
    Laws.map grade (records.realize sites (records.globalsOf sites Δ point.val) result)
        (meaningOn (records.force sites located value') region' translated point) =
      Laws.map grade (records.realize sites (records.globalsOf sites Δ point.val) result)
        (meaning (sites.target (.thunk grade result) located path) (targets path)
          (records.payloadEnv path.captures payload (records.suffix (Γ := Γ) Δ point.val))) :=
      congrArg _ (dispatched.trans placed)
    _ = meaning (sites.source (.thunk grade result) located path)
        (sites.safe _ located path)
        (records.realizeEnv sites path.captures
          (records.payloadEnv path.captures payload (records.suffix (Γ := Γ) Δ point.val))) := by
      rw [← globalsSame]
      exact siteEq
    _ = meaningOn value region safe.force_child ⟨_, included _ point.property⟩ :=
      (congrArg _
          (records.realizeEnv_payload sites path.captures payload
            (records.suffix (Γ := Γ) Δ point.val))).trans
        valueEq.symm
    _ = meaningOn (Syntax.Core.Phrase.force value) region safe ⟨_, included _ point.property⟩ :=
      (forceOn_apply _ safe safe.force_child _).symm

theorem _root_.RePPL.Ch.Defun.Records.square_forceThunk {Δ : Syntax.Core.Ctx}
    {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    {body : Syntax.Core.Code (Δ ++ Γ) grade result} {body'}
    (bodySquare : records.Square sites body body') :
    records.Square sites (.force (.thunk body)) body' :=
  fun region region' included safe =>
    (bodySquare region region' included safe.force_child.thunk_body).elim fun translated agrees =>
      ⟨translated,
        fun point =>
          (agrees point).trans ((forceOn_apply _ safe safe.force_child _).trans
            (thunkOn_apply _ _ safe.force_child.thunk_body _)).symm⟩

/-! ### Every derivation keeps the square -/

/-- **The square.** A derivation of the translation certifies that, on every
pair of regions, the translated phrase means the source phrase read through
realization. -/
@[trust_claim] theorem _root_.RePPL.Ch.Defun.Records.square {Δ : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} {source : Syntax.Core.Phrase (Δ ++ Γ) judgment}
    {target : Syntax.Core.Phrase (records.ctx (Δ ++ Γ)) (records.judgment judgment)}
    (translates : Translate.Translates records sites source target) :
    records.Square sites source target := by
  induction translates with
  | var boundVar => exact records.square_var sites boundVar
  | unit => exact records.square_unit sites
  | atomEq _ _ left right => exact records.square_atomEq sites left right
  | indexEq _ _ left right => exact records.square_indexEq sites left right
  | indexArith op _ _ left right => exact records.square_indexArith sites op left right
  | literal form value => exact records.square_literal sites form value
  | pair _ _ first second => exact records.square_pair sites first second
  | projectFirst _ child => exact records.square_projectFirst sites child
  | projectSecond _ child => exact records.square_projectSecond sites child
  | inl _ child => exact records.square_inl sites child
  | inr _ child => exact records.square_inr sites child
  | valueSumCases _ _ _ scrutinee first second =>
      exact records.square_valueSumCases sites scrutinee first second
  | lamSite located path captures strengthened =>
      exact records.square_lamSite sites located path captures strengthened
  | beta found _ reduced => exact records.square_beta sites found reduced
  | letLam _ _ body value => exact records.square_letLam sites body value
  | appDispatch located _ _ _ function value siteBodies =>
      exact records.square_appDispatch sites located function value siteBodies
  | ite _ _ _ condition first second => exact records.square_ite sites condition first second
  | nullary op => exact records.square_nullary sites op
  | unary op _ child => exact records.square_unary sites op child
  | binary op _ _ first second => exact records.square_binary sites op first second
  | reduce op numeric _ child => exact records.square_reduce sites op numeric child
  | tabulate _ body => exact records.square_tabulate sites body
  | tensorIndex _ _ tensor index => exact records.square_tensorIndex sites tensor index
  | dotGeneral spec numeric valid _ _ lhs rhs =>
      exact records.square_dotGeneral sites spec numeric valid lhs rhs
  | scatterAdd numeric _ _ _ baseTensor indices updates =>
      exact records.square_scatterAdd sites numeric baseTensor indices updates
  | roll _ child => exact records.square_roll sites child
  | unroll same _ child => exact records.square_unroll sites same child
  | fold same _ _ bodies tree => exact records.square_fold sites same bodies tree
  | argsNil => exact records.square_argsNil sites
  | argsCons _ _ first rest => exact records.square_argsCons sites first rest
  | ret _ value => exact records.square_ret sites value
  | prim primitive _ arguments => exact records.square_prim sites primitive arguments
  | lift _ body => exact records.square_lift sites body
  | promote _ body => exact records.square_promote sites body
  | fail => exact records.square_fail sites
  | bind _ _ source body => exact records.square_bind sites source body
  | stateFix _ _ initial step => exact records.square_stateFix sites initial step
  | foldM _ _ _ initial step rows => exact records.square_foldM sites initial step rows
  | score _ weight => exact records.square_score sites weight
  | normalizeOk _ body => exact records.square_normalizeOk sites body
  | sumCases _ _ _ scrutinee first second =>
      exact records.square_sumCases sites scrutinee first second
  | thunkSite located path captures strengthened =>
      exact records.square_thunkSite sites located path captures strengthened
  | forceDispatch located _ _ value siteBodies =>
      exact records.square_forceDispatch sites located value siteBodies
  | forceThunk _ body => exact records.square_forceThunk sites body

theorem _root_.RePPL.Ch.Defun.Records.codeSquare {Δ : Syntax.Core.Ctx}
    {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    {source : Syntax.Core.Code (Δ ++ Γ) grade result}
    {target : Syntax.Core.Code (records.ctx (Δ ++ Γ)) grade (records.ty result)}
    (translates : Translate.Translates records sites source target) :
    records.CodeSquare sites source target :=
  (records.codeSquare_iff sites).mpr (records.square sites translates)

/-! ### The boundary -/

/-- A context with no closure type translates to itself. -/
theorem _root_.RePPL.Ch.Defun.Records.ctx_of_closureFree :
    (context : Syntax.Core.Ctx) →
      (∀ ty ∈ context, Records.closureFree ty = true) →
      records.ctx context = context
  | [], _ => rfl
  | ty :: context, free =>
      (congr
        (congrArg List.cons (Records.translate_of_closureFree records.record (free ty (.head _))))
        (ctx_of_closureFree context fun other mem => free other (.tail _ mem)) :
        records.ty ty :: records.ctx context = ty :: context)

/-- Realizing a context with no closure type casts it. -/
theorem _root_.RePPL.Ch.Defun.Records.realizeGlobals_eq_castEnv :
    (context : Syntax.Core.Ctx) →
      (free : ∀ ty ∈ context, Records.closureFree ty = true) →
      (input : (environment (records.ctx context)).Carrier) →
      records.realizeGlobals context free input =
        castEnv (records.ctx_of_closureFree context free) input
  | [], _, _ => rfl
  | ty :: context, free, input =>
      (congr
          (congrArg Prod.mk
            (congrArg
              (fun (morphism : Hom (Types.space (records.ty ty)) (Types.space ty)) =>
                morphism (Prod.fst input))
              (records.realizeFree_eq_castHom ty (free ty (.head _)))))
          (realizeGlobals_eq_castEnv context (fun other mem => free other (.tail _ mem))
            (Prod.snd input))).trans
        (castEnv_cons _ _ _ input).symm

end Records

/-- **Defunctionalization refines.** A program whose context and result hold
no closure type has, on every region where it is safe, a translation read at
the same context and type that is safe there with the same law. -/
@[trust_claim] theorem codeSquare_lawRefines {Γ : Syntax.Core.Ctx} {records : Records}
    {sites : Translate.Sites Γ records} {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (free : Records.closureFree result = true) {program : Syntax.Core.Code Γ grade result}
    {target : Syntax.Core.Code (records.ctx Γ) grade (records.ty result)}
    (square : records.CodeSquare sites (Δ := []) program target) :
    LawRefines program
      (castCode (records.ctx_of_closureFree Γ sites.globals)
        (Records.translate_of_closureFree records.record free) target) := by
  intro region safe
  have same := records.ctx_of_closureFree Γ sites.globals
  have sameTy := Records.translate_of_closureFree records.record free
  have included : ∀ input,
      region (castEnv same input) →
        region (records.realizeEnv sites [] input) := fun input member =>
          (congrArg region (records.realizeGlobals_eq_castEnv Γ sites.globals input)).mpr member
  obtain ⟨translated, agrees⟩ := square region
    (fun input => region (castEnv same input)) included safe
  refine ⟨castCode_safe same sameTy translated, Hom.ext fun point => ?_⟩
  have realizeCast : records.realize sites
        (records.globalsOf sites [] (castEnv same.symm point.val)) result =
      Realize.castHom sameTy :=
    (records.realize_of_closureFree sites _ result free).trans
      (records.realizeFree_eq_castHom result free)
  rw [meaningOn_castCode same sameTy target translated, ← realizeCast]
  let targetRegion : Region (records.ctx Γ) := fun input => region (castEnv same input)
  let targetPoint : targetRegion.space.Carrier :=
    ⟨castEnv same.symm point.val,
      (congrArg region (castEnv_apply_symm same point.val)).mpr point.property⟩
  have pointAgrees := Laws.embed_injective grade (Types.space result)
    ((Laws.embed_map grade
      (records.realize sites (records.globalsOf sites [] targetPoint.val) result)
      (meaningOn target _ translated targetPoint)).trans
        (Simulate.Deterministic.map_of (agrees targetPoint)))
  refine pointAgrees.trans
    (congrArg (meaningOn program region safe) (Subtype.ext ?_))
  exact (records.realizeGlobals_eq_castEnv Γ sites.globals _).trans
    (castEnv_apply_symm same point.val)

@[trust_claim] theorem lawRefines {Γ : Syntax.Core.Ctx} {records : Records}
    {sites : Translate.Sites Γ records} {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (free : Records.closureFree result = true) {program : Syntax.Core.Code Γ grade result}
    {target : Syntax.Core.Code (records.ctx Γ) grade (records.ty result)}
    (translates : Translate.Translates records sites (Δ := []) program target) :
    LawRefines program
      (castCode (records.ctx_of_closureFree Γ sites.globals)
        (Records.translate_of_closureFree records.record free) target) :=
  codeSquare_lawRefines free (records.codeSquare sites translates)

end RePPL.Ch.Defun.Law
