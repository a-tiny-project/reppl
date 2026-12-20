module

public import RePPL.Ch.Surface
public import RePPL.Ch.Defun.Records
public import RePPL.Ch.Meaning.Safe.Build
public import RePPL.Ch.Surface.Derived.Normalize
public import RePPL.Ch.Surface.Derived.Bool
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# Defunctionalization, as a relation checked against its records

A program `p : Code Γ g τ` translates to a program over the records of its
closures. The translation is a relation, `Translates records sites`, between a
source phrase in a context `Δ ++ Γ` and a target phrase in the translated
context, so that the records and the site bodies, which depend on the whole
program, are fixed beforehand. An untrusted compiler chooses them, and a
derivation of the relation certifies its output.

- A **site** rule (`lamSite`, `thunkSite`) ties a `lam` or `thunk` to a site of
  its key: the body is the site's body renamed from its captures, an equation
  the kernel checks. The target is the site's record, the tuple of the captured
  locals injected along the site's path.
- A **dispatch** rule (`appDispatch`, `forceDispatch`) turns an application or
  a force into a case over the key's sites. Each branch places the site's
  translated body by substitution: the argument for the parameter, the
  payload's components for the captures, and the program context's variables
  beneath the locals. The rule carries every site body's own derivation, so a
  derivation is finite exactly when dispatch does not loop.
- **Binding forms** keep their lambdas: a beta redex (`letLam`) and a fold's
  algebra (`fold`), one lambda per sort (`lamAlgebra`), each body translated
  with its argument read at the translated layer. A tree's
  `roll` and `unroll` translate their layer, read at the translated declaration's
  layer (`translate_layer`). `force (thunk c)` translates as `c` (`forceThunk`).
- A **normalizer projection** (`normalizeOk`) translates as the projection of
  the translated body. Its `ok` thunk is the normalizer's own and is forced at
  once, so it is never a site.
- Every other construct translates structurally. Scalar operations keep their
  operation (`unaryCode` and the rest), because their types are ground. A
  literal keeps its value at its closure-free type.

-/

namespace RePPL.Ch.Defun.Translate

inductive BetaStep {context : Syntax.Core.Ctx} :
    {judgment : Syntax.Core.Judgment} →
      Syntax.Core.Phrase context judgment → Syntax.Core.Phrase context judgment → Prop where
  | head {argument result : Syntax.Type.Ty}
      (body : Syntax.Core.Val (argument :: context) result) (value : Syntax.Core.Val context argument) :
      BetaStep (.app (.lam body) value) (body.instantiate value)
  | function {argument result : Syntax.Type.Ty}
      {source target : Syntax.Core.Val context (.arrow argument result)}
      (value : Syntax.Core.Val context argument) :
      BetaStep source target → BetaStep (.app source value) (.app target value)

def beta? : {context : Syntax.Core.Ctx} → {judgment : Syntax.Core.Judgment} →
    Syntax.Core.Phrase context judgment → Option (Syntax.Core.Phrase context judgment)
  | _, _, .app (.lam body) value => some (body.instantiate value)
  | _, _, .app function value => (fun next => Syntax.Core.Phrase.app next value) <$> beta? function
  | _, _, _ => none
termination_by structural _ _ phrase => phrase

theorem beta?_step {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (source : Syntax.Core.Phrase context judgment) (target : Syntax.Core.Phrase context judgment)
    (found : beta? source = some target) : BetaStep source target := by
  induction source
  case app function value functionIH _ =>
    cases function
    case lam body => cases found; exact .head body value
    case app =>
      simp only [beta?] at found
      obtain ⟨next, foundNext, same⟩ := Option.map_eq_some_iff.mp found
      subst target
      exact .function value (functionIH next foundNext)
    all_goals cases found
  all_goals cases found

/-- Whether a phrase normalizes, memoizes and recurses nowhere, and neither
promotes nor fails. Every other construct is safe wherever its children are; a
fold recurses only on its finite tree. -/
def total :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      Syntax.Core.Phrase context judgment →
      Bool
  | _, _, .var _ => true
  | _, _, .unit => true
  | _, _, .atomEq left right => total left && total right
  | _, _, .indexEq left right => total left && total right
  | _, _, .indexArith _ left right => total left && total right
  | _, _, .literal _ _ => true
  | _, _, .pair left right => total left && total right
  | _, _, .projectFirst child => total child
  | _, _, .projectSecond child => total child
  | _, _, .inl child => total child
  | _, _, .inr child => total child
  | _, _, .valueSumCases scrutinee left right => total scrutinee && total left && total right
  | _, _, .lam body => total body
  | _, _, .app function argument => total function && total argument
  | _, _, .ite condition left right => total condition && total left && total right
  | _, _, .nullary _ => true
  | _, _, .unary _op child => total child
  | _, _, .binary _op left right => total left && total right
  | _, _, .reduce _ _ child => total child
  | _, _, .tabulate body => total body
  | _, _, .tensorIndex tensor index => total tensor && total index
  | _, _, .dotGeneral _ _ _ lhs rhs => total lhs && total rhs
  | _, _, .scatterAdd _ baseTensor indices updates =>
      total baseTensor && total indices && total updates
  | _, _, .argsNil => true
  | _, _, .argsCons first rest => total first && total rest
  | _, _, .ret value => total value
  | _, _, .prim _ arguments => total arguments
  | _, _, .lift body => total body
  | _, _, .bind source body => total source && total body
  | _, _, .score weight => total weight
  | _, _, .sumCases scrutinee left right => total scrutinee && total left && total right
  | _, _, .superpose _ body => total body
  | _, _, .mem _ _ => false
  | _, _, .memRec _ _ _ _ => false
  | _, _, .vmap values body => total values && total body
  | _, _, .thunk body => total body
  | _, _, .force child => total child
  | _, _, .promote _ => false
  | _, _, .fail => false
  | _, _, .fix _ _ => false
  | _, _, .rankFix _ _ _ _ => false
  | _, _, .foldM initial step rows => total initial && total step && total rows
  | _, _, .normalizeTotal _ => false
  | _, _, .roll child => total child
  | _, _, .unroll child _ => total child
  | _, _, .fold algebra tree _ => total algebra && total tree
termination_by structural _ _ phrase => phrase

/-- Evidence that a phrase is total. -/
abbrev Total {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) : Prop :=
  total phrase = true

/-- A local of the inner part of a context, read in the whole context. -/
def localVar :
    {locals : Syntax.Core.Ctx} →
      (Γ : Syntax.Core.Ctx) →
      {ty : Syntax.Type.Ty} →
      Syntax.Core.Var locals ty →
      Syntax.Core.Var (locals ++ Γ) ty
  | _, _, _, .head => .head
  | _, Γ, _, .tail boundVar => .tail (localVar Γ boundVar)

/-- A variable of the program context, read beneath the locals. -/
def globalVar :
    (locals : Syntax.Core.Ctx) →
      {Γ : Syntax.Core.Ctx} →
      {ty : Syntax.Type.Ty} →
      Syntax.Core.Var Γ ty →
      Syntax.Core.Var (locals ++ Γ) ty
  | [], _, _, boundVar => boundVar
  | _ :: locals, _, _, boundVar => .tail (globalVar locals boundVar)

/-- Put `head` for the newest variable and `tail` for the rest. -/
def consSubst {source context : Syntax.Core.Ctx} {bound : Syntax.Type.Ty}
    (head : Syntax.Core.Val context bound) (tail : Syntax.Binding.Substitution source context) :
    Syntax.Binding.Substitution (bound :: source) context
  | _, .head => head
  | _, .tail boundVar => tail boundVar

/-- A value read at an equal type. -/
@[reducible] def castVal {context : Syntax.Core.Ctx} {ty other : Syntax.Type.Ty} (same : ty = other)
    (value : Syntax.Core.Val context ty) : Syntax.Core.Val context other :=
  same ▸ value

/-- A phrase read at an equal context and an equal judgment. -/
@[reducible] def castPhrase {context other : Syntax.Core.Ctx}
    {judgment judgment' : Syntax.Core.Judgment} (sameContext : context = other)
    (sameJudgment : judgment = judgment') (phrase : Syntax.Core.Phrase context judgment) :
    Syntax.Core.Phrase other judgment' :=
  sameJudgment ▸ sameContext ▸ phrase

/-- A fold algebra of one lambda per sort, paired right-nested as the
algebra's type is. A declaration with no sorts has the unit algebra. -/
def lamAlgebraAlgebra {context : Syntax.Core.Ctx} (child : Nat → Syntax.Type.Ty) :
    Syntax.Type.Fold.TyFold.Lazy.Algebra (fun _ => Unit)
      (fun {children} fields =>
        (result : Nat → Syntax.Type.Ty) →
          ((sort : Fin children.length) →
            Syntax.Core.Val (Syntax.Type.Ty.sumOf ((fields.at sort).parts child) :: context)
              (result sort)) →
          Syntax.Core.Val context (Syntax.Type.Fields.algebraOver child fields result))
      (fun _ => Unit) where
  unit := ()
  bool := ()
  atom := ()
  nat := ()
  real := fun _ => ()
  index := fun _ => ()
  product := fun _ _ _ _ => ()
  sum := fun _ _ _ _ => ()
  arrow := fun _ _ _ _ => ()
  tensor := fun _ _ _ => ()
  thunk := fun _ _ _ => ()
  data := fun _ _ _ _ => ()
  fieldsNil := fun _ _ => ch% ()
  fieldsCons := fun head tail _ rest result bodies => by
    let first : Syntax.Core.Val context
        (.arrow (Syntax.Type.Ty.sumOf (head.parts child)) (result 0)) :=
      ch% fun layer => bodies ⟨0, Nat.succ_pos _⟩
    cases tail with
    | nil => exact first
    | cons next tail =>
        exact ch% (first, rest () (fun sort => result (sort + 1)) fun sort => bodies sort.succ)
  listNil := ()
  listCons := fun _ _ _ _ => ()

def lamAlgebra {context : Syntax.Core.Ctx} (child : Nat → Syntax.Type.Ty)
    {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children)
    (result : Nat → Syntax.Type.Ty)
    (bodies : (sort : Fin children.length) →
      Syntax.Core.Val (Syntax.Type.Ty.sumOf ((fields.at sort).parts child) :: context)
        (result sort)) :
    Syntax.Core.Val context (Syntax.Type.Fields.algebraOver child fields result) :=
  Syntax.Type.Fold.TyFold.Lazy.walkFields (lamAlgebraAlgebra child) fields result bodies

def lamAlgebraTy {context : Syntax.Core.Ctx} (child : Nat → Syntax.Type.Ty) (ty : Syntax.Type.Ty) :
    Unit :=
  Syntax.Type.Fold.TyFold.Lazy.walk (lamAlgebraAlgebra (context := context) child) ty

def lamAlgebraList {context : Syntax.Core.Ctx} (child : Nat → Syntax.Type.Ty)
    {ctors : List (List Nat)} (fields : Syntax.Type.FieldList ctors) : Unit :=
  Syntax.Type.Fold.TyFold.Lazy.walkList (lamAlgebraAlgebra (context := context) child) fields

run_meta Syntax.Type.FoldStep.addTyFoldUnfolding ``lamAlgebraTy ``lamAlgebra ``lamAlgebraList `RePPL.Ch.Syntax.Type.Fold.TyFold.Lazy

/-- The locals a site captures, as variables of the locals where it stands. -/
inductive Captures (locals : Syntax.Core.Ctx) : Syntax.Core.Ctx → Type where
  | nil : Captures locals []
  | cons {ty : Syntax.Type.Ty} {captures : Syntax.Core.Ctx} : Syntax.Core.Var locals ty → Captures locals captures →
      Captures locals (ty :: captures)

namespace Layout

/-- A site's record value: its payload injected along the site's path. -/
def _root_.RePPL.Ch.Defun.Records.Layout.inject (translate : Syntax.Type.Ty → Syntax.Type.Ty)
    {context : Syntax.Core.Ctx} :
    {layout : Records.Layout} →
      (path : layout.Path) →
      Syntax.Core.Val context (Records.tuple (path.captures.map translate)) →
      Syntax.Core.Val context (layout.ty translate)
  | .leaf _, .here, payload => payload
  | .node _ _, .left path, payload => ch% inl (inject translate path payload)
  | .node _ _, .right path, payload => ch% inr (inject translate path payload)

/-- A value case over a layout's sites, each branch binding its site's
payload. A leaf binds its payload by substitution, and a node is a sum case. -/
def _root_.RePPL.Ch.Defun.Records.Layout.valueCases (translate : Syntax.Type.Ty → Syntax.Type.Ty)
    {result : Syntax.Type.Ty} :
    (layout : Records.Layout) →
      {context : Syntax.Core.Ctx} →
      Syntax.Core.Val context (layout.ty translate) →
      ((path : layout.Path) →
        Syntax.Core.Val (Records.tuple (path.captures.map translate) :: context) result) →
      Syntax.Core.Val context result
  | .leaf _, _, scrutinee, branch => (branch .here).instantiate scrutinee
  | .node left right, context, scrutinee, branch =>
      let leftBranch :=
        left.valueCases translate
          (ch% site ⊢ site : Syntax.Core.Val (left.ty translate :: context) (left.ty translate))
          fun path =>
            (branch (.left path)).rename
              (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken (left.ty translate)))
      let rightBranch :=
        right.valueCases translate
          (ch% site ⊢ site : Syntax.Core.Val (right.ty translate :: context) (right.ty translate))
          fun path =>
            (branch (.right path)).rename
              (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken (right.ty translate)))
      ch% match scrutinee with
        | inl site => leftBranch
        | inr site => rightBranch

/-- A code case over a layout's sites, as `valueCases`. -/
def _root_.RePPL.Ch.Defun.Records.Layout.codeCases (translate : Syntax.Type.Ty → Syntax.Type.Ty)
    {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty} :
    (layout : Records.Layout) →
      {context : Syntax.Core.Ctx} →
      Syntax.Core.Val context (layout.ty translate) →
      ((path : layout.Path) →
        Syntax.Core.Code (Records.tuple (path.captures.map translate) :: context) grade result) →
      Syntax.Core.Code context grade result
  | .leaf _, _, scrutinee, branch => (branch .here).instantiate scrutinee
  | .node left right, context, scrutinee, branch =>
      let leftBranch :=
        left.codeCases translate
          (ch% site ⊢ site : Syntax.Core.Val (left.ty translate :: context) (left.ty translate))
          fun path =>
            (branch (.left path)).rename
              (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken (left.ty translate)))
      let rightBranch :=
        right.codeCases translate
          (ch% site ⊢ site : Syntax.Core.Val (right.ty translate :: context) (right.ty translate))
          fun path =>
            (branch (.right path)).rename
              (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken (right.ty translate)))
      ch% match scrutinee with
        | inl site => leftBranch
        | inr site => rightBranch

end Layout

@[trust_claim] structure Sites (Γ : Syntax.Core.Ctx) (records : Records) where
  source : (key : Records.Key) → {layout : Records.Layout} → records.layout key = some layout →
    (path : layout.Path) → Syntax.Core.Phrase ((key.parameters ++ path.captures) ++ Γ) key.body
  target : (key : Records.Key) → {layout : Records.Layout} → records.layout key = some layout →
    (path : layout.Path) →
      Syntax.Core.Phrase (records.ctx ((key.parameters ++ path.captures) ++ Γ)) (records.judgment key.body)
  safe : ∀ (key : Records.Key) {layout : Records.Layout} (located : records.layout key = some layout)
    (path : layout.Path), Meaning.Safe (source key located path) Probability.Measure.Set.univ
  globals : ∀ ty ∈ Γ, Records.closureFree ty = true

namespace Records

variable (records : Records)

/-- A variable keeps its position, at its translated type. -/
@[reducible] def _root_.RePPL.Ch.Defun.Records.var :
    {context : Syntax.Core.Ctx} →
      {ty : Syntax.Type.Ty} →
      Syntax.Core.Var context ty →
      Syntax.Core.Var (records.ctx context) (records.ty ty)
  | _, _, .head => .head
  | _, _, .tail boundVar => .tail (var boundVar)

/-- A variable of the translated program context, read beneath translated
locals. -/
def _root_.RePPL.Ch.Defun.Records.globalVar :
    (locals : Syntax.Core.Ctx) →
      {Γ : Syntax.Core.Ctx} →
      {ty : Syntax.Type.Ty} →
      Syntax.Core.Var (records.ctx Γ) ty →
      Syntax.Core.Var (records.ctx (locals ++ Γ)) ty
  | [], _, _, boundVar => boundVar
  | _ :: locals, _, _, boundVar => .tail (globalVar locals boundVar)

/-- A site's record payload: the tuple of its captured locals. -/
def _root_.RePPL.Ch.Defun.Records.payload {locals : Syntax.Core.Ctx} (Γ : Syntax.Core.Ctx) :
    {captures : Syntax.Core.Ctx} →
      Captures locals captures →
      Syntax.Core.Val (records.ctx (locals ++ Γ)) (Records.tuple (captures.map records.ty))
  | [], .nil => ch% ()
  | _ :: _, .cons boundVar rest =>
      let captured := Syntax.Core.Phrase.var (records.var (localVar Γ boundVar))
      ch% (captured, payload Γ rest)

/-- A site's record: its payload injected along its path. -/
def _root_.RePPL.Ch.Defun.Records.inject {context : Syntax.Core.Ctx} {key : Records.Key}
    {layout : Records.Layout} (located : records.layout key = some layout) (path : layout.Path)
    (payload : Syntax.Core.Val context (Records.tuple (path.captures.map records.ty))) :
    Syntax.Core.Val context (records.record key) :=
  castVal (records.record_some located).symm (layout.inject records.ty path payload)

/-- Read a site's captures out of its payload, and the program context through
`globals`. -/
def _root_.RePPL.Ch.Defun.Records.payloadSubst {Γ context : Syntax.Core.Ctx}
    (globals : Syntax.Binding.Renaming (records.ctx Γ) context) :
    (captures : Syntax.Core.Ctx) →
      Syntax.Core.Val context (Records.tuple (captures.map records.ty)) →
      Syntax.Binding.Substitution (records.ctx (captures ++ Γ)) context
  | [], _ => fun boundVar => .var (globals boundVar)
  | head :: captures, payload =>
      consSubst (ch% (payload : records.ty head × Records.tuple (captures.map records.ty)).1)
        (payloadSubst globals captures
          (ch% (payload : records.ty head × Records.tuple (captures.map records.ty)).2))

/-- The program context of a call's translated context, beneath its payload. -/
def _root_.RePPL.Ch.Defun.Records.callGlobals {Γ : Syntax.Core.Ctx} (locals : Syntax.Core.Ctx)
    (payload : Syntax.Type.Ty) :
    Syntax.Binding.Renaming (records.ctx Γ) (payload :: records.ctx (locals ++ Γ)) :=
  fun boundVar => .tail (records.globalVar locals boundVar)

/-- A thunk site's translated code placed at a force: its captures read from
the payload at the head, and the program context beneath the force's locals. -/
def _root_.RePPL.Ch.Defun.Records.forceSubst {Γ Δ : Syntax.Core.Ctx} (captures : Syntax.Core.Ctx) :
    Syntax.Binding.Substitution (records.ctx (captures ++ Γ))
      (Records.tuple (captures.map records.ty) :: records.ctx (Δ ++ Γ)) :=
  records.payloadSubst (records.callGlobals Δ _) captures (ch% payload ⊢ payload)

/-- A function site's translated body placed at a call: the argument for its
parameter, and its captures and the program context as at a force. -/
def _root_.RePPL.Ch.Defun.Records.callSubst {Γ Δ : Syntax.Core.Ctx} {argument : Syntax.Type.Ty}
    (captures : Syntax.Core.Ctx)
    (value : Syntax.Core.Val (records.ctx (Δ ++ Γ)) (records.ty argument)) :
    Syntax.Binding.Substitution (records.ctx ((argument :: captures) ++ Γ))
      (Records.tuple (captures.map records.ty) :: records.ctx (Δ ++ Γ)) :=
  consSubst (value.weaken (Records.tuple (captures.map records.ty))) (records.forceSubst captures)

/-- Apply a function record: a case over the key's sites, each placing the
site's translated body at the argument, its payload and the program context. -/
def _root_.RePPL.Ch.Defun.Records.apply {Γ : Syntax.Core.Ctx} (sites : Sites Γ records)
    {Δ : Syntax.Core.Ctx} {argument result : Syntax.Type.Ty} {layout : Records.Layout}
    (located : records.layout (.arrow argument result) = some layout)
    (function : Syntax.Core.Val (records.ctx (Δ ++ Γ)) (records.ty (.arrow argument result)))
    (value : Syntax.Core.Val (records.ctx (Δ ++ Γ)) (records.ty argument)) :
    Syntax.Core.Val (records.ctx (Δ ++ Γ)) (records.ty result) :=
  layout.valueCases records.ty (castVal (records.record_some located) function) fun path =>
    (sites.target (.arrow argument result) located path).subst
      (records.callSubst path.captures value)

/-- Force a thunk record: a case over the key's sites, each placing the site's
translated code at its payload and the program context. -/
def _root_.RePPL.Ch.Defun.Records.force {Γ : Syntax.Core.Ctx} (sites : Sites Γ records)
    {Δ : Syntax.Core.Ctx} {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    {layout : Records.Layout} (located : records.layout (.thunk grade result) = some layout)
    (value : Syntax.Core.Val (records.ctx (Δ ++ Γ)) (records.ty (.thunk grade result))) :
    Syntax.Core.Code (records.ctx (Δ ++ Γ)) grade (records.ty result) :=
  layout.codeCases records.ty (castVal (records.record_some located) value) fun path =>
    (sites.target (.thunk grade result) located path).subst
      (records.forceSubst (Δ := Δ) path.captures)

/-- A constant keeps its operation: its type is ground. -/
def _root_.RePPL.Ch.Defun.Records.nullaryCode {context : Syntax.Core.Ctx} :
    {result : Syntax.Type.Ty} →
      Syntax.Core.NullaryOp result →
      Syntax.Core.Val context (records.ty result)
  | _, .pi => .nullary .pi
  | _, .positions shape => .nullary (.positions shape)

/-- A unary operation keeps its operation: its types are ground. -/
def _root_.RePPL.Ch.Defun.Records.unaryCode {context : Syntax.Core.Ctx} :
    {operand result : Syntax.Type.Ty} →
      Syntax.Core.UnaryOp operand result →
      Syntax.Core.Val context (records.ty operand) →
      Syntax.Core.Val context (records.ty result)
  | _, _, .widen le, operand => .unary (.widen le) operand
  | _, _, .clamp, operand => .unary .clamp operand
  | _, _, .classify d, operand => .unary (.classify d) operand
  | _, _, .sqrt row, operand => .unary (.sqrt row) operand
  | _, _, .exp, operand => .unary .exp operand
  | _, _, .log, operand => .unary .log operand
  | _, _, .log1p, operand => .unary .log1p operand
  | _, _, .natToReal, operand => .unary .natToReal operand
  | _, _, .natFloor, operand => .unary .natFloor operand
  | _, _, .neg, operand => .unary .neg operand
  | _, _, .lgamma, operand => .unary .lgamma operand
  | _, _, .sin, operand => .unary .sin operand
  | _, _, .cos, operand => .unary .cos operand
  | _, _, .atan, operand => .unary .atan operand
  | _, _, .normalCdf, operand => .unary .normalCdf operand
  | _, _, .logNormalCdf, operand => .unary .logNormalCdf operand
  | _, _, .tanh, operand => .unary .tanh operand
  | _, _, .logistic, operand => .unary .logistic operand

/-- A binary operation keeps its operation: its types are ground. -/
def _root_.RePPL.Ch.Defun.Records.binaryCode {context : Syntax.Core.Ctx} :
    {left right result : Syntax.Type.Ty} →
      Syntax.Core.BinaryOp left right result →
      Syntax.Core.Val context (records.ty left) →
      Syntax.Core.Val context (records.ty right) →
      Syntax.Core.Val context (records.ty result)
  | _, _, _, .add row, left, right => .binary (.add row) left right
  | _, _, _, .mul row, left, right => .binary (.mul row) left right
  | _, _, _, .sub, left, right => .binary .sub left right
  | _, _, _, .div row, left, right => .binary (.div row) left right
  | _, _, _, .lt d, left, right => .binary (.lt d) left right
  | _, _, _, .natEq, left, right => .binary .natEq left right
  | _, _, _, .natAdd, left, right => .binary .natAdd left right
  | _, _, _, .natSub, left, right => .binary .natSub left right
  | _, _, _, .natMul, left, right => .binary .natMul left right
  | _, _, _, .natDiv, left, right => .binary .natDiv left right
  | _, _, _, .natMod, left, right => .binary .natMod left right
  | _, _, _, .natLt, left, right => .binary .natLt left right

/-- A reduction keeps its operation: its carrier is numeric. -/
def _root_.RePPL.Ch.Defun.Records.reduceCode {context : Syntax.Core.Ctx}
    {shape : Syntax.Type.Shape} :
    {element : Syntax.Type.Ty} →
      Syntax.Core.Reduction →
      Syntax.Core.Numeric element →
      Syntax.Core.Val context (records.ty (.tensor shape element)) →
      Syntax.Core.Val context (records.ty element)
  | _, op, .real domain row, tensor => .reduce op (.real domain row) tensor

/-- A generalized contraction keeps its operation: its carrier is numeric. -/
def _root_.RePPL.Ch.Defun.Records.dotGeneralCode {context : Syntax.Core.Ctx}
    {lhsShape rhsShape outShape : Syntax.Type.Shape} :
    {element : Syntax.Type.Ty} →
      (spec : Syntax.Core.DotGeneralSpec) →
      Syntax.Core.Numeric element →
      PLift (spec.outputShape? lhsShape rhsShape = some outShape) →
      Syntax.Core.Val context (records.ty (.tensor lhsShape element)) →
      Syntax.Core.Val context (records.ty (.tensor rhsShape element)) →
      Syntax.Core.Val context (records.ty (.tensor outShape element))
  | _, spec, .real domain row, valid, lhs, rhs =>
      .dotGeneral spec (.real domain row) valid.down lhs rhs

/-- A scatter-add keeps its operation: its carrier is numeric. -/
def _root_.RePPL.Ch.Defun.Records.scatterAddCode {context : Syntax.Core.Ctx}
    {targetShape updateShape : Syntax.Type.Shape} :
    {element : Syntax.Type.Ty} →
      Syntax.Core.Numeric element →
      Syntax.Core.Val context (records.ty (.tensor targetShape element)) →
      Syntax.Core.Val context (records.ty (.tensor updateShape (.index targetShape))) →
      Syntax.Core.Val context (records.ty (.tensor updateShape element)) →
      Syntax.Core.Val context (records.ty (.tensor targetShape element))
  | _, .real domain row, baseTensor, indices, updates =>
      .scatterAdd (.real domain row) baseTensor indices updates

/-- A primitive keeps itself: its signature is ground. -/
def _root_.RePPL.Ch.Defun.Records.primCode {context : Syntax.Core.Ctx} :
    (primitive : Syntax.Core.Prim) →
      Syntax.Core.Phrase context (.args (primitive.parameters.map records.ty)) →
      Syntax.Core.Code context primitive.grade (records.ty primitive.result)
  | .uniform, arguments => .prim .uniform arguments
  | .require (.positiveTotal shape), arguments => .prim (.require (.positiveTotal shape)) arguments
end Records

/-- A literal's type holds no closure type. -/
theorem LiteralForm.closureFree :
    {place : Syntax.Core.LiteralPlace} →
      {ty : Syntax.Type.Ty} →
      Syntax.Core.LiteralForm place ty →
      Records.closureFree ty = true
  | _, _, .bool | _, _, .nat | _, _, .real _ | _, _, .index _ | _, _, .atom => rfl
  | _, _, .product left right =>
      Bool.and_eq_true_iff.mpr ⟨LiteralForm.closureFree left, LiteralForm.closureFree right⟩
  | _, .tensor _ elementTy, .tensor _ element =>
      (LiteralForm.closureFree element : Records.closureFree elementTy = true)

namespace Records

variable (records : Records)

/-- A literal keeps its value: its type holds no closure type. -/
def _root_.RePPL.Ch.Defun.Records.literalCode {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (form : Syntax.Core.LiteralForm .top ty) (value : form.Carrier) :
    Syntax.Core.Val context (records.ty ty) :=
  castVal (Records.translate_of_closureFree records.record (LiteralForm.closureFree form)).symm
    (.literal form value)

end Records

namespace Captures

/-- A site body reads its captures where the site captured them, and the
program context where it stands. -/
def toRenaming {locals : Syntax.Core.Ctx} (Γ : Syntax.Core.Ctx) :
    {captures : Syntax.Core.Ctx} →
      Captures locals captures →
      Syntax.Binding.Renaming (captures ++ Γ) (locals ++ Γ)
  | [], .nil => fun boundVar => globalVar locals boundVar
  | _ :: _, .cons boundVar rest =>
      Syntax.Binding.Renaming.extend (toRenaming Γ rest) (localVar Γ boundVar)

end Captures

/-- A translated phrase for a source phrase under these records and sites. The
source is in a context `Δ ++ Γ`, where `Γ` is the program context, and the
target in its translation. -/
@[trust_claim] inductive Translates {Γ : Syntax.Core.Ctx} (records : Records) (sites : Sites Γ records) :
    {Δ : Syntax.Core.Ctx} → {judgment : Syntax.Core.Judgment} → Syntax.Core.Phrase (Δ ++ Γ) judgment →
      Syntax.Core.Phrase (records.ctx (Δ ++ Γ)) (records.judgment judgment) → Prop where
  | var {Δ : Syntax.Core.Ctx} {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (Δ ++ Γ) ty) :
      Translates records sites (.var boundVar) (.var (records.var boundVar))
  | unit {Δ : Syntax.Core.Ctx} : Translates records sites (Δ := Δ) .unit .unit
  | atomEq {Δ : Syntax.Core.Ctx} {left right : Syntax.Core.Val (Δ ++ Γ) .atom} {left' right'} :
      Translates records sites left left' → Translates records sites right right' →
      Translates records sites (.atomEq left right) (.atomEq left' right')
  | indexEq {Δ : Syntax.Core.Ctx} {shape : Syntax.Type.Shape} {left right : Syntax.Core.Val (Δ ++ Γ) (.index shape)} {left' right'} :
      Translates records sites left left' → Translates records sites right right' →
      Translates records sites (.indexEq left right) (.indexEq left' right')
  | indexArith {Δ : Syntax.Core.Ctx} {n m : Nat} (op : Syntax.Core.IndexArith) {left : Syntax.Core.Val (Δ ++ Γ) (.index [n])}
      {right : Syntax.Core.Val (Δ ++ Γ) (.index [m])} {left' right'} :
      Translates records sites left left' → Translates records sites right right' →
      Translates records sites (.indexArith op left right) (.indexArith op left' right')
  | literal {Δ : Syntax.Core.Ctx} {ty : Syntax.Type.Ty} (form : Syntax.Core.LiteralForm .top ty) (value : form.Carrier) :
      Translates records sites (Δ := Δ) (.literal form value) (records.literalCode form value)
  | pair {Δ : Syntax.Core.Ctx} {left right : Syntax.Type.Ty} {first : Syntax.Core.Val (Δ ++ Γ) left} {second : Syntax.Core.Val (Δ ++ Γ) right}
      {first' second'} :
      Translates records sites first first' → Translates records sites second second' →
      Translates records sites (.pair first second) (.pair first' second')
  | projectFirst {Δ : Syntax.Core.Ctx} {left right : Syntax.Type.Ty} {child : Syntax.Core.Val (Δ ++ Γ) (.product left right)} {child'} :
      Translates records sites child child' →
      Translates records sites (.projectFirst child) (.projectFirst child')
  | projectSecond {Δ : Syntax.Core.Ctx} {left right : Syntax.Type.Ty} {child : Syntax.Core.Val (Δ ++ Γ) (.product left right)}
      {child'} :
      Translates records sites child child' →
      Translates records sites (.projectSecond child) (.projectSecond child')
  | inl {Δ : Syntax.Core.Ctx} {left right : Syntax.Type.Ty} {child : Syntax.Core.Val (Δ ++ Γ) left} {child'} :
      Translates records sites child child' →
      Translates records sites (.inl (right := right) child) (.inl child')
  | inr {Δ : Syntax.Core.Ctx} {left right : Syntax.Type.Ty} {child : Syntax.Core.Val (Δ ++ Γ) right} {child'} :
      Translates records sites child child' →
      Translates records sites (.inr (left := left) child) (.inr child')
  | valueSumCases {Δ : Syntax.Core.Ctx} {left right result : Syntax.Type.Ty} {scrutinee : Syntax.Core.Val (Δ ++ Γ) (.sum left right)}
      {first : Syntax.Core.Val ((left :: Δ) ++ Γ) result} {second : Syntax.Core.Val ((right :: Δ) ++ Γ) result}
      {scrutinee' first' second'} :
      Translates records sites scrutinee scrutinee' → Translates records sites first first' →
      Translates records sites second second' →
      Translates records sites (.valueSumCases scrutinee first second)
        (.valueSumCases scrutinee' first' second')
  | lamSite {Δ : Syntax.Core.Ctx} {argument result : Syntax.Type.Ty} {layout : Records.Layout}
      (located : records.layout (.arrow argument result) = some layout) (path : layout.Path)
      (captures : Captures Δ path.captures) {body : Syntax.Core.Val ((argument :: Δ) ++ Γ) result}
      (strengthened : body = (sites.source (.arrow argument result) located path).rename
        (Syntax.Binding.Renaming.lift (captures.toRenaming Γ))) :
      Translates records sites (.lam body)
        (records.inject located path (records.payload Γ captures))
  | beta {Δ : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
      {source reduced : Syntax.Core.Val (Δ ++ Γ) ty} {target}
      (found : beta? source = some reduced) :
      Translates records sites reduced target → Translates records sites source target
  | letLam {Δ : Syntax.Core.Ctx} {argument result : Syntax.Type.Ty} {body : Syntax.Core.Val ((argument :: Δ) ++ Γ) result}
      {value : Syntax.Core.Val (Δ ++ Γ) argument} {body' value'} :
      Translates records sites body body' → Translates records sites value value' →
      Translates records sites (.app (.lam body) value) (.app (.lam body') value')
  | appDispatch {Δ : Syntax.Core.Ctx} {argument result : Syntax.Type.Ty} {layout : Records.Layout}
      (located : records.layout (.arrow argument result) = some layout)
      {function : Syntax.Core.Val (Δ ++ Γ) (.arrow argument result)} {value : Syntax.Core.Val (Δ ++ Γ) argument}
      {function' value'} :
      Translates records sites function function' → Translates records sites value value' →
      (∀ path : layout.Path, Translates records sites
        (Δ := Records.Key.parameters (.arrow argument result) ++ path.captures)
        (sites.source (.arrow argument result) located path)
        (sites.target (.arrow argument result) located path)) →
      Translates records sites (.app function value) (records.apply sites located function' value')
  | ite {Δ : Syntax.Core.Ctx} {result : Syntax.Type.Ty} {condition : Syntax.Core.Val (Δ ++ Γ) .bool} {first second : Syntax.Core.Val (Δ ++ Γ) result}
      {condition' first' second'} :
      Translates records sites condition condition' → Translates records sites first first' →
      Translates records sites second second' →
      Translates records sites (.ite condition first second) (.ite condition' first' second')
  | nullary {Δ : Syntax.Core.Ctx} {result : Syntax.Type.Ty} (op : Syntax.Core.NullaryOp result) :
      Translates records sites (Δ := Δ) (.nullary op) (records.nullaryCode op)
  | unary {Δ : Syntax.Core.Ctx} {operand result : Syntax.Type.Ty} (op : Syntax.Core.UnaryOp operand result)
      {child : Syntax.Core.Val (Δ ++ Γ) operand} {child'} :
      Translates records sites child child' →
      Translates records sites (.unary op child) (records.unaryCode op child')
  | binary {Δ : Syntax.Core.Ctx} {left right result : Syntax.Type.Ty} (op : Syntax.Core.BinaryOp left right result)
      {first : Syntax.Core.Val (Δ ++ Γ) left} {second : Syntax.Core.Val (Δ ++ Γ) right} {first' second'} :
      Translates records sites first first' → Translates records sites second second' →
      Translates records sites (.binary op first second) (records.binaryCode op first' second')
  | reduce {Δ : Syntax.Core.Ctx} {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty} (op : Syntax.Core.Reduction) (numeric : Syntax.Core.Numeric element)
      {child : Syntax.Core.Val (Δ ++ Γ) (.tensor shape element)} {child'} :
      Translates records sites child child' →
      Translates records sites (.reduce op numeric child) (records.reduceCode op numeric child')
  | tabulate {Δ : Syntax.Core.Ctx} {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
      {body : Syntax.Core.Val ((.index shape :: Δ) ++ Γ) element} {body'} :
      Translates records sites body body' →
      Translates records sites (.tabulate body) (.tabulate body')
  | tensorIndex {Δ : Syntax.Core.Ctx} {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
      {tensor : Syntax.Core.Val (Δ ++ Γ) (.tensor shape element)} {index : Syntax.Core.Val (Δ ++ Γ) (.index shape)}
      {tensor' index'} :
      Translates records sites tensor tensor' → Translates records sites index index' →
      Translates records sites (.tensorIndex tensor index) (.tensorIndex tensor' index')
  | dotGeneral {Δ : Syntax.Core.Ctx} {lhsShape rhsShape outShape : Syntax.Type.Shape}
      {element : Syntax.Type.Ty} (spec : Syntax.Core.DotGeneralSpec)
      (numeric : Syntax.Core.Numeric element)
      (valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape))
      {lhs : Syntax.Core.Val (Δ ++ Γ) (.tensor lhsShape element)}
      {rhs : Syntax.Core.Val (Δ ++ Γ) (.tensor rhsShape element)} {lhs' rhs'} :
      Translates records sites lhs lhs' → Translates records sites rhs rhs' →
      Translates records sites (.dotGeneral spec numeric valid lhs rhs)
        (records.dotGeneralCode spec numeric valid lhs' rhs')
  | scatterAdd {Δ : Syntax.Core.Ctx} {targetShape updateShape : Syntax.Type.Shape}
      {element : Syntax.Type.Ty} (numeric : Syntax.Core.Numeric element)
      {baseTensor : Syntax.Core.Val (Δ ++ Γ) (.tensor targetShape element)}
      {indices : Syntax.Core.Val (Δ ++ Γ) (.tensor updateShape (.index targetShape))}
      {updates : Syntax.Core.Val (Δ ++ Γ) (.tensor updateShape element)}
      {baseTensor' indices' updates'} :
      Translates records sites baseTensor baseTensor' →
      Translates records sites indices indices' →
      Translates records sites updates updates' →
      Translates records sites (.scatterAdd numeric baseTensor indices updates)
        (records.scatterAddCode numeric baseTensor' indices' updates')
  | roll {Δ : Syntax.Core.Ctx} {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children} {sort : Nat}
      {child : Syntax.Core.Val (Δ ++ Γ) (Syntax.Type.Ty.layer children fields sort)} {child'} :
      Translates records sites child child' →
      Translates records sites (.roll child)
        (.roll (castVal (Records.translate_layer records.record children fields sort) child'))
  | unroll {Δ : Syntax.Core.Ctx} {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children} {sort : Nat} {layer : Syntax.Type.Ty}
      {child : Syntax.Core.Val (Δ ++ Γ) (.data children fields sort)} (same : Syntax.Type.Ty.layer children fields sort = layer)
      {child'} :
      Translates records sites child child' →
      Translates records sites (.unroll child ⟨same⟩)
        (.unroll child'
          ⟨(Records.translate_layer records.record children fields sort).symm.trans (congrArg records.ty same)⟩)
  | fold {Δ : Syntax.Core.Ctx} {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children} {results : List Syntax.Type.Ty}
      {sort : Nat} {result : Syntax.Type.Ty} (same : results.getD sort .unit = result)
      {bodies : (sort : Fin children.length) →
        Syntax.Core.Val ((Syntax.Type.Ty.sumOf ((fields.at sort).parts fun child => results.getD child .unit) :: Δ) ++ Γ)
          (results.getD sort .unit)}
      {tree : Syntax.Core.Val (Δ ++ Γ) (.data children fields sort)}
      {bodies' : (sort : Fin children.length) →
        Syntax.Core.Phrase (records.ctx ((Syntax.Type.Ty.sumOf ((fields.at sort).parts fun child => results.getD child .unit)
          :: Δ) ++ Γ)) (records.judgment (.val (results.getD sort .unit)))} {tree'} :
      (∀ sort, Translates records sites (bodies sort) (bodies' sort)) →
      Translates records sites tree tree' →
      Translates records sites
        (.fold (lamAlgebra (fun child => results.getD child .unit) fields
          (fun sort => results.getD sort .unit) bodies) tree ⟨same⟩)
        (.fold (results := results.map records.ty)
          (lamAlgebra (fun child => (results.map records.ty).getD child .unit)
            (Records.translateFields records.record fields)
            (fun sort => (results.map records.ty).getD sort .unit) fun sort =>
              castPhrase
                (congrArg (· :: records.ctx (Δ ++ Γ))
                  (Records.translate_layerOver records.record fields
                    (Records.translate_getD records.record results) sort))
                (congrArg Syntax.Core.Judgment.val (Records.translate_getD records.record results sort))
                (bodies' sort))
          tree'
          ⟨(Records.translate_getD records.record results sort).symm.trans (congrArg records.ty same)⟩)
  | argsNil {Δ : Syntax.Core.Ctx} : Translates records sites (Δ := Δ) .argsNil .argsNil
  | argsCons {Δ : Syntax.Core.Ctx} {ty : Syntax.Type.Ty} {types : List Syntax.Type.Ty} {first : Syntax.Core.Val (Δ ++ Γ) ty}
      {rest : Syntax.Core.Phrase (Δ ++ Γ) (.args types)} {first' rest'} :
      Translates records sites first first' → Translates records sites rest rest' →
      Translates records sites (.argsCons first rest) (.argsCons first' rest')
  | ret {Δ : Syntax.Core.Ctx} {result : Syntax.Type.Ty} {value : Syntax.Core.Val (Δ ++ Γ) result} {value'} :
      Translates records sites value value' →
      Translates records sites (.ret value) (.ret value')
  | prim {Δ : Syntax.Core.Ctx} (primitive : Syntax.Core.Prim) {arguments : Syntax.Core.Phrase (Δ ++ Γ) (.args primitive.parameters)}
      {arguments'} :
      Translates records sites arguments arguments' →
      Translates records sites (.prim primitive arguments) (records.primCode primitive arguments')
  | lift {Δ : Syntax.Core.Ctx} {result : Syntax.Type.Ty} {body : Syntax.Core.Code (Δ ++ Γ) .prob result} {body'} :
      Translates records sites body body' →
      Translates records sites (.lift body) (.lift body')
  | promote {Δ : Syntax.Core.Ctx} {result : Syntax.Type.Ty} {body : Syntax.Core.Code (Δ ++ Γ) .sfin result} {body'} :
      Translates records sites body body' →
      Translates records sites (.promote body) (.promote body')
  | fail {Δ : Syntax.Core.Ctx} {result : Syntax.Type.Ty} :
      Translates records sites (Δ := Δ) (.fail (result := result)) .fail
  | bind {Δ : Syntax.Core.Ctx} {first result : Syntax.Type.Ty} {left right : Syntax.Type.Grade} {source : Syntax.Core.Code (Δ ++ Γ) left first}
      {body : Syntax.Core.Code ((first :: Δ) ++ Γ) right result} {source' body'} :
      Translates records sites source source' → Translates records sites body body' →
      Translates records sites (.bind source body) (.bind source' body')
  | stateFix {Δ : Syntax.Core.Ctx} {state result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
      {initial : Syntax.Core.Val (Δ ++ Γ) state}
      {step : Syntax.Core.Code ((state :: Δ) ++ Γ) grade (.sum state result)} {initial' step'} :
      Translates records sites initial initial' → Translates records sites step step' →
      Translates records sites (Syntax.Core.Code.stateFix initial step)
        (Syntax.Core.Code.stateFix initial' step')
  | foldM {Δ : Syntax.Core.Ctx} {element state : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
      {initial : Syntax.Core.Code (Δ ++ Γ) grade state}
      {step : Syntax.Core.Code ((element :: state :: Δ) ++ Γ) grade state}
      {rows : Syntax.Core.Val (Δ ++ Γ) (.list element)} {initial' step' rows'} :
      Translates records sites initial initial' → Translates records sites step step' →
      Translates records sites rows rows' →
      Translates records sites (.foldM initial step rows) (.foldM initial' step' rows')
  | score {Δ : Syntax.Core.Ctx} {weight : Syntax.Core.Val (Δ ++ Γ) (.real .nonneg)} {weight'} :
      Translates records sites weight weight' →
      Translates records sites (.score weight) (.score weight')
  | normalizeOk {Δ : Syntax.Core.Ctx} {result : Syntax.Type.Ty} {body : Syntax.Core.Code (Δ ++ Γ) .sfin result} {body'} :
      Translates records sites body body' →
      Translates records sites (Syntax.Core.Code.normalizeOk body) (Syntax.Core.Code.normalizeOk body')
  | sumCases {Δ : Syntax.Core.Ctx} {left right result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
      {scrutinee : Syntax.Core.Val (Δ ++ Γ) (.sum left right)} {first : Syntax.Core.Code ((left :: Δ) ++ Γ) grade result}
      {second : Syntax.Core.Code ((right :: Δ) ++ Γ) grade result} {scrutinee' first' second'} :
      Translates records sites scrutinee scrutinee' → Translates records sites first first' →
      Translates records sites second second' →
      Translates records sites (.sumCases scrutinee first second)
        (.sumCases scrutinee' first' second')
  | thunkSite {Δ : Syntax.Core.Ctx} {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty} {layout : Records.Layout}
      (located : records.layout (.thunk grade result) = some layout) (path : layout.Path)
      (captures : Captures Δ path.captures) {body : Syntax.Core.Code (Δ ++ Γ) grade result}
      (strengthened : body = (sites.source (.thunk grade result) located path).rename
        (captures.toRenaming Γ)) :
      Translates records sites (.thunk body)
        (records.inject located path (records.payload Γ captures))
  | forceDispatch {Δ : Syntax.Core.Ctx} {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty} {layout : Records.Layout}
      (located : records.layout (.thunk grade result) = some layout)
      {value : Syntax.Core.Val (Δ ++ Γ) (.thunk grade result)} {value'} :
      Translates records sites value value' →
      (∀ path : layout.Path, Translates records sites
        (Δ := Records.Key.parameters (.thunk grade result) ++ path.captures)
        (sites.source (.thunk grade result) located path)
        (sites.target (.thunk grade result) located path)) →
      Translates records sites (.force value) (records.force sites located value')
  | forceThunk {Δ : Syntax.Core.Ctx} {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty} {body : Syntax.Core.Code (Δ ++ Γ) grade result} {body'} :
      Translates records sites body body' →
      Translates records sites (.force (.thunk body)) body'

end RePPL.Ch.Defun.Translate
