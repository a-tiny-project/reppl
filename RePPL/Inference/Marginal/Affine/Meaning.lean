module
import RePPL.Ch.Syntax.EvalSimp
import Probability.Real.Grind

public import RePPL.Inference.Marginal.Affine.Form
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # What a read term means

The reader gives each term it reads a `Meaning`: an affine form for a real, a
part for a list of nodes, a pair of meanings, or a row of the table for a value
that reads no node. `Meaning.Denotes` says which value a meaning is at a
reading of the rows and a list of nodes.

- `leaf` interns a term over rows as a row, and `lowerLeaf` does it for a
  source term whose variables all have rows, through a `Lowering` of the
  scope onto those rows.
- `Meaning.row?` is the row of a meaning that reads no node, and `finish`
  applies a function row to argument rows.
- Each step has its law as a `Spec`.
-/

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Affine.Meaning

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Binding.PartialRenaming RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base
open RePPL.Inference.Marginal.Affine.Table
open Probability.Measure.Real (Carrier)
open Probability.Real.Construction.Dedekind (add mul zero)
open Probability.Analysis.Gaussian (dot)
open Probability.Real
open RePPL.Distributions.Functions.List (rat_zero realList reals)
open Surface.Derived.ListLaw (denoteEncode denoteDecode)

variable {context : Ctx}

/-- What a read term is: a form, a part of the nodes, a pair, a part viewed as
empty or as its first entry and the rest, or a row. A pair may record whether it
has a row: `some (some row)` when it has one, `some none` when it has none, and
`none` when that is not yet known. `row?` answers a recorded pair at once. -/
inductive _root_.RePPL.Inference.Marginal.Affine.Meaning : Ty → Type where
  | form : Form → Meaning (.real .all)
  | part : Form.Part → Meaning (.list (.real .all))
  | pair {left right : Ty} : Meaning left → Meaning right → (row : Option (Option Nat) := none) →
      Meaning (.product left right)
  | view : Form.Part → Meaning (.sum .unit (.product (.real .all) (.list (.real .all))))
  | held {ty : Ty} : Nat → Meaning ty

/-- The meanings a function term is applied to, outermost first. -/
inductive Args : Ty → Ty → Type where
  | nil {ty : Ty} : Args ty ty
  | cons {argument result final : Ty} : Meaning argument → Args result final →
      Args (.arrow argument result) final

def ofRow (ty : Ty) (row : Nat) : Meaning ty :=
  if real : ty = .real .all then real ▸ .form ⟨some row, []⟩ else .held row

def asForm : Meaning (.real .all) → Form
  | .form inner => inner
  | .held row => ⟨some row, []⟩

/-- A term over rows as a row. A term outside the evaluated fragment or of a
suspended type has no row. -/
def leaf {ty : Ty} (args : Ctx) (refs : Refs args) (body : Val (args ++ context) ty) :
    Form.M context Nat :=
  if pure : body.admitted = true then
    if whole : ty.total = true then Form.intern (.leaf args refs ty body pure whole)
    else Form.refuse (.notRead "a value of a suspended type")
  else Form.refuse (.notRead "a term outside the evaluated fragment")

/-- The scope's variables that have rows, as a leaf's bound rows, with the
renaming of the scope onto them and the renaming back. -/
structure Lowering (context scope : Ctx) where
  args : Ctx
  refs : Refs args
  lower : PartialRenaming scope (args ++ context)
  back : (ty : Ty) → Var (args ++ context) ty → Var scope ty
  inverse : ∀ {ty : Ty} (boundVar : Var scope ty) (image : Var (args ++ context) ty),
    lower boundVar = some image → back ty image = boundVar

/-- A new scope variable that has row `row`. -/
def Lowering.keep {scope : Ctx} {bound : Ty} (lowering : Lowering context scope) (row : Nat) :
    Lowering context (bound :: scope) where
  args := bound :: lowering.args
  refs := .cons row lowering.refs
  lower := PartialRenaming.lift lowering.lower
  back := consRename .head fun ty inner => .tail (lowering.back ty inner)
  inverse := keep_inverse lowering.lower lowering.back lowering.inverse

/-- A new scope variable that has no row. -/
def Lowering.skip {scope : Ctx} {bound : Ty} (lowering : Lowering context scope) :
    Lowering context (bound :: scope) where
  args := lowering.args
  refs := lowering.refs
  lower := skipHead lowering.lower
  back := fun ty inner => .tail (lowering.back ty inner)
  inverse := skip_inverse lowering.lower lowering.back lowering.inverse

/-- A source term whose variables all have rows, as a row over the rows it
mentions. -/
def lowerLeaf {scope : Ctx} {ty : Ty} (term : Val scope ty) (lowering : Lowering context scope) :
    Form.M context (Meaning ty) :=
  match renameOption term lowering.lower with
  | some body =>
      if admitted : body.admitted = true then
        if whole : ty.total = true then do
          let row ← Form.intern ((prune ⟨lowering.args, lowering.refs, body, admitted⟩).row whole)
          pure (Meaning.ofRow ty row)
        else Form.refuse (.notRead "a value of a suspended type")
      else Form.refuse (.notRead "a term outside the evaluated fragment")
  | none => Form.refuse (.notRead "an operation on the nodes")

def _root_.RePPL.Inference.Marginal.Affine.Form.row? : Form → Form.M context (Option Nat)
  | ⟨some row, []⟩ => pure (some row)
  | ⟨none, []⟩ =>
      do
        let row ← leaf [] .nil (ch% 0 : Val ([] ++ context) (.real .all))
        pure (some row)
  | ⟨_, _ :: _⟩ => pure none

/-- The row of a meaning that reads no node. -/
def row? : {ty : Ty} → Meaning ty → Form.M context (Option Nat)
  | _, .form inner => inner.row?
  | _, .part _ => pure none
  | _, .view _ => pure none
  | _, .pair _ _ (some found) => pure found
  | _, .pair (left := left) (right := right) first second none =>
      do
        match ← first.row? with
        | none => pure none
        | some one =>
            match ← second.row? with
            | none => pure none
            | some other =>
                do
                  let row ← leaf [left, right] (.cons one (.cons other .nil))
                    (Phrase.pair (.var .head) (.var (.tail .head)) : Val ([left, right] ++ context)
                      (.product left right))
                  pure (some row)
  | _, .held row => pure (some row)

/-- A pair of two meanings that records whether it has a row. The components
are asked once, here; `row?` then answers the pair without asking them again. -/
def pairOf {left right : Ty} (first : Meaning left) (second : Meaning right) :
    Form.M context (Meaning (.product left right)) := do
  let found ← (Meaning.pair first second).row?
  pure (.pair first second (some found))

def first {left right : Ty} : Meaning (.product left right) → Form.M context (Meaning left)
  | .pair first _ _ => pure first
  | .held row =>
      do
        let projected ← leaf [.product left right] (.cons row .nil)
          (Phrase.projectFirst (.var .head) : Val ([.product left right] ++ context) left)
        pure (Meaning.ofRow left projected)

def second {left right : Ty} : Meaning (.product left right) → Form.M context (Meaning right)
  | .pair _ second _ => pure second
  | .held row =>
      do
        let projected ← leaf [.product left right] (.cons row .nil)
          (Phrase.projectSecond (.var .head) : Val ([.product left right] ++ context) right)
        pure (Meaning.ofRow right projected)

/-- A meaning applied to argument meanings. A function is a row, and it is
applied to arguments that are rows. -/
def finish : {ty final : Ty} → Meaning ty → Args ty final → Form.M context (Meaning final)
  | _, _, meaning, .nil => pure meaning
  | _, _, .held function, .cons (argument := argumentTy) (result := resultTy) argument rest =>
      do
        let argumentRow ← argument.row?
        match argumentRow with
        | some row =>
            do
              let applied ← leaf [.arrow argumentTy resultTy, argumentTy]
                (.cons function (.cons row .nil))
                (Phrase.app (.var .head) (.var (.tail .head)) : Val
                  ([.arrow argumentTy resultTy, argumentTy] ++ context) resultTy)
              finish (Meaning.ofRow resultTy applied) rest
        | none =>
            Form.refuse (.notRead
              "a function value applied to a read of the nodes (write the function as a helper)")

noncomputable section

/-- A list as empty or as its first entry and the rest. -/
def viewOf {element : Ty} (list : (Ty.list element).denote base) :
    Unit ⊕ (element.denote base × (Ty.list element).denote base) :=
  match denoteDecode base element list with
  | [] => .inl ()
  | head :: tail => .inr (head, denoteEncode base element tail)

/-- The value a meaning is at a reading of the rows and a list of nodes. -/
def Denotes (values : Lookup) (nodes : List Carrier) :
    {ty : Ty} → Meaning ty → ty.denote base → Prop
  | _, .form inner => fun (real : (Ty.real .all).denote base) => inner.Denotes values nodes real.val
  | _, .part inner =>
      fun (list : (Ty.list (.real .all)).denote base) =>
        inner.slice values nodes = some (reals list)
  | _, .pair (left := left) (right := right) first second row =>
      fun (both : left.denote base × right.denote base) =>
        Meaning.Denotes values nodes first both.1 ∧
          Meaning.Denotes values nodes second both.2 ∧
          ∀ stored, row = some (some stored) → values stored (.product left right) = some both
  | _, .view inner =>
      fun viewed => ∃ list, inner.slice values nodes = some list ∧ viewed = viewOf (realList list)
  | ty, .held row => fun value => values row ty = some value

/-- The result of a function value at the values the argument meanings are. -/
def Args.Denotes (values : Lookup) (nodes : List Carrier) :
    {ty final : Ty} → Args ty final → ty.denote base → final.denote base → Prop
  | _, _, .nil => fun function result => function = result
  | _, _, .cons (argument := argumentTy) (result := resultTy) meaning rest =>
      fun (function : argumentTy.denote base → resultTy.denote base) result =>
        ∃ value,
          meaning.Denotes values nodes value ∧
            Args.Denotes values nodes rest (function value) result

/-- The lowering's rows are read at the values of the scope variables they
stand for. -/
def Lowering.Agrees {scope : Ctx} (lowering : Lowering context scope) (values : Lookup)
    (env : Env base context) (σ : Env base scope) : Prop :=
  lowering.refs.env? values env = some (Renaming.eval base (asRenaming lowering.back) σ)

theorem Lowering.keep_agrees {scope : Ctx} {bound : Ty} (lowering : Lowering context scope)
    {values : Lookup} {env : Env base context} {σ : Env base scope} (row : Nat)
    (value : bound.denote base) (agrees : lowering.Agrees values env σ)
    (read : values row bound = some value) :
    (lowering.keep (bound := bound) row).Agrees values env (value, σ) := by
  show ((values row bound).bind fun head =>
      (lowering.refs.env? values env).bind fun below => some (head, below)) = _
  rw [read, agrees]
  rfl

theorem Lowering.skip_agrees {scope : Ctx} {bound : Ty} (lowering : Lowering context scope)
    {values : Lookup} {env : Env base context} {σ : Env base scope} (value : bound.denote base)
    (agrees : lowering.Agrees values env σ) :
    (lowering.skip (bound := bound)).Agrees values env (value, σ) :=
  agrees

theorem add_zero (real : Carrier) : add real zero = real := by
  real_grind

theorem ofRow_denotes {values : Lookup} {nodes : List Carrier} (ty : Ty) (row : Nat)
    (value : ty.denote base) (read : values row ty = some value) :
    (Meaning.ofRow ty row).Denotes values nodes value := by
  unfold Meaning.ofRow
  split
  · next real =>
    subst real
    exact ⟨value.val, zero, read, rfl, (add_zero value.val).symm⟩
  · exact read

theorem asForm_denotes {values : Lookup} {nodes : List Carrier} (meaning : Meaning (.real .all))
    (real : (Ty.real .all).denote base) (held : meaning.Denotes values nodes real) :
    meaning.asForm.Denotes values nodes real.val := by
  cases meaning with
  | form inner => exact held
  | held row => exact ⟨real.val, zero, held, rfl, (add_zero real.val).symm⟩

theorem leaf_spec (env : Env base context) {ty : Ty} (args : Ctx) (refs : Refs args)
    (body : Val (args ++ context) ty) :
    Form.Spec env (leaf args refs body) fun row values =>
      ∃ pure : Pure body,
        ∀ argEnv,
          refs.env? values env = some argEnv →
            values row ty = some (body.eval base pure argEnv) := by
  unfold leaf
  split
  · next pure =>
    split
    · next whole =>
      refine Form.Spec.weaken (Form.Spec.intern (.leaf args refs ty body pure whole))
        fun row values read => ⟨pure, fun argEnv held => ?_⟩
      obtain ⟨wanted, valued, found⟩ := read
      have known : (Row.leaf args refs ty body pure whole).value? values env =
          some (body.eval base pure argEnv) := by
        show (refs.env? values env).map (fun argEnv => body.eval base pure argEnv) = _
        rw [held]
        rfl
      have agree := Option.some.inj (valued.symm.trans known)
      subst agree
      exact found
    · exact Form.Spec.refuse _
  · exact Form.Spec.refuse _

/-- A lowered term's row is read at the term's value. -/
theorem lowerLeaf_spec (env : Env base context) (nodes : List Carrier) {scope : Ctx} {ty : Ty}
    (term : Val scope ty) (lowering : Lowering context scope) :
    Form.Spec env (lowerLeaf term lowering) fun meaning values =>
      ∀ (σ : Env base scope) (pure : Pure term),
        lowering.Agrees values env σ → meaning.Denotes values nodes (term.eval base pure σ) := by
  unfold lowerLeaf
  split
  · next body lowered =>
    split
    · next bodyPure =>
      split
      · next whole =>
        refine Form.Spec.bind _ (Form.Spec.intern _) fun row =>
          Form.Spec.pure _ fun values read σ pure agrees => ?_
        obtain ⟨wanted, valued, found⟩ := read
        obtain ⟨smallEnv, smallHeld, same⟩ :=
          prune_value ⟨lowering.args, lowering.refs, body, bodyPure⟩ values env _ agrees
        have known : ((prune ⟨lowering.args, lowering.refs, body, bodyPure⟩).row whole).value?
            values env = some (body.eval base bodyPure
              (Renaming.eval base (asRenaming lowering.back) σ)) := by
          show ((prune ⟨lowering.args, lowering.refs, body, bodyPure⟩).refs.env? values env).map
            _ = _
          rw [smallHeld]
          exact congrArg some same
        have agree := Option.some.inj (valued.symm.trans known)
        subst agree
        rw [eval_of_renameOption lowering.lower (asRenaming lowering.back) body term pure
          lowering.inverse lowered bodyPure σ] at found
        exact Meaning.ofRow_denotes ty row _ found
      · exact Form.Spec.refuse _
    · exact Form.Spec.refuse _
  · exact Form.Spec.refuse _

theorem _root_.RePPL.Inference.Marginal.Affine.Form.row?_spec (env : Env base context)
    (nodes : List Carrier) (form : Form) :
    Form.Spec env form.row? fun found values =>
      ∀ real,
        form.Denotes values nodes real →
          ∀ row,
            found = some row →
              values row (.real .all) = some (Carrier.Stock.Real.realLift real) := by
  obtain ⟨offset, terms⟩ := form
  cases terms with
  | cons term rest =>
      simp only [Form.row?]
      exact Form.Spec.pure _ fun values real _ row same => by cases same
  | nil =>
      cases offset with
      | some stored =>
          simp only [Form.row?]
          refine Form.Spec.pure _ fun values real held row same => ?_
          cases same
          obtain ⟨offsetReal, sum, offsetHeld, sumHeld, rfl⟩ := held
          have isZero : sum = zero := sumHeld
          rw [isZero, add_zero]
          exact offsetHeld
      | none =>
          simp only [Form.row?]
          refine Form.Spec.bind _ (leaf_spec env [] .nil _) fun stored =>
            Form.Spec.pure _ fun values read real held row same => ?_
          cases same
          obtain ⟨pure, read⟩ := read
          obtain ⟨offsetReal, sum, offsetHeld, sumHeld, rfl⟩ := held
          have offsetZero : offsetReal = zero := offsetHeld
          have sumZero : sum = zero := sumHeld
          rw [offsetZero, sumZero, add_zero]
          refine (read env rfl).trans (congrArg some (Subtype.ext ?_))
          simp only [phrase_eval, LiteralForm.denote]
          exact rat_zero

/-- The row of a meaning that has one is read at the meaning's value. -/
theorem row?_spec (env : Env base context) (nodes : List Carrier) :
    ∀ {ty : Ty} (meaning : Meaning ty),
      Form.Spec env meaning.row? fun found values =>
        ∀ value,
          meaning.Denotes values nodes value → ∀ row, found = some row → values row ty = some value
  | _, .form inner => by
      simp only [Meaning.row?]
      exact Form.Spec.weaken (Form.row?_spec env nodes inner)
        fun found values step value held row same => step value.val held row same
  | _, .part _ => by
      simp only [Meaning.row?]
      exact Form.Spec.pure _ fun values value _ row same => by cases same
  | _, .view _ => by
      simp only [Meaning.row?]
      exact Form.Spec.pure _ fun values value _ row same => by cases same
  | _, .held stored => by
      simp only [Meaning.row?]
      refine Form.Spec.pure _ fun values value held row same => ?_
      cases same
      exact held
  | _, .pair _ _ (some found) => by
      simp only [Meaning.row?]
      exact Form.Spec.pure _ fun values value held row same => held.2.2 row (congrArg some same)
  | _, .pair (left := left) (right := right) first second none => by
      simp only [Meaning.row?]
      refine Form.Spec.bind _ (Meaning.row?_spec env nodes first) fun firstRow => ?_
      cases firstRow with
      | none => exact Form.Spec.pure _ fun values _ value _ row same => by cases same
      | some one =>
          refine Form.Spec.bind _ (Meaning.row?_spec env nodes second) fun secondRow => ?_
          cases secondRow with
          | none => exact Form.Spec.pure _ fun values _ _ value _ row same => by cases same
          | some other =>
              refine Form.Spec.bind _ (leaf_spec env _ _ _) fun stored =>
                Form.Spec.pure _ fun values read secondStep firstStep value held row same => ?_
              cases same
              obtain ⟨pure, read⟩ := read
              obtain ⟨firstValue, secondValue⟩ := value
              have firstRead := firstStep firstValue held.1 one rfl
              have secondRead := secondStep secondValue held.2.1 other rfl
              refine (read (firstValue, (secondValue, env)) ?_).trans
                (by simp only [phrase_eval, Var.get])
              show ((values one left).bind fun head =>
                  ((values other right).bind fun next =>
                      (some env).bind fun below => some (next, below)).bind
                    fun below => some (head, below)) = _
              rw [firstRead, secondRead]
              rfl

/-- A pair built by `pairOf` is read at the pair's value. -/
theorem pairOf_spec (env : Env base context) (nodes : List Carrier) {left right : Ty}
    (first : Meaning left) (second : Meaning right) :
    Form.Spec env (Meaning.pairOf first second) fun out values =>
      ∀ both : left.denote base × right.denote base,
        (Meaning.pair first second).Denotes values nodes both → out.Denotes values nodes both := by
  simp only [Meaning.pairOf]
  exact Form.Spec.bind _ (Meaning.row?_spec env nodes (.pair first second)) fun found =>
    Form.Spec.pure _ fun values rowed both held =>
      ⟨held.1, held.2.1, fun stored same => rowed both held stored (Option.some.inj same)⟩

theorem first_spec (env : Env base context) (nodes : List Carrier) {left right : Ty}
    (meaning : Meaning (.product left right)) :
    Form.Spec env meaning.first fun out values =>
      ∀ both : left.denote base × right.denote base,
        meaning.Denotes values nodes both → out.Denotes values nodes both.1 := by
  cases meaning with
  | pair first second _ =>
      simp only [Meaning.first]
      exact Form.Spec.pure _ fun values both held => held.1
  | held row =>
      simp only [Meaning.first]
      refine Form.Spec.bind _ (leaf_spec env _ _ _) fun projected =>
        Form.Spec.pure _ fun values read both held => ?_
      obtain ⟨pure, read⟩ := read
      refine Meaning.ofRow_denotes left projected both.1
        ((read (both, env) ?_).trans (by simp only [phrase_eval, Var.get]))
      show ((values row (.product left right)).bind fun head =>
          (some env).bind fun below => some (head, below)) = _
      rw [held]
      rfl

theorem second_spec (env : Env base context) (nodes : List Carrier) {left right : Ty}
    (meaning : Meaning (.product left right)) :
    Form.Spec env meaning.second fun out values =>
      ∀ both : left.denote base × right.denote base,
        meaning.Denotes values nodes both → out.Denotes values nodes both.2 := by
  cases meaning with
  | pair first second _ =>
      simp only [Meaning.second]
      exact Form.Spec.pure _ fun values both held => held.2.1
  | held row =>
      simp only [Meaning.second]
      refine Form.Spec.bind _ (leaf_spec env _ _ _) fun projected =>
        Form.Spec.pure _ fun values read both held => ?_
      obtain ⟨pure, read⟩ := read
      refine Meaning.ofRow_denotes right projected both.2
        ((read (both, env) ?_).trans (by simp only [phrase_eval, Var.get]))
      show ((values row (.product left right)).bind fun head =>
          (some env).bind fun below => some (head, below)) = _
      rw [held]
      rfl

/-- A meaning applied to argument meanings is the function's value at the
arguments' values. -/
theorem finish_spec (env : Env base context) (nodes : List Carrier) :
    ∀ {ty final : Ty} (meaning : Meaning ty) (arguments : Args ty final),
      Form.Spec env (finish meaning arguments) fun out values =>
        ∀ function result,
          meaning.Denotes values nodes function →
            arguments.Denotes values nodes function result →
            out.Denotes values nodes result
  | _, _, meaning, .nil => by
      simp only [finish]
      refine Form.Spec.pure _ fun values function result held same => ?_
      have equal : function = result := same
      rw [← equal]
      exact held
  | _, _, .held stored, .cons (argument := argumentTy) (result := resultTy) argument rest => by
      simp only [finish]
      refine Form.Spec.bind _ (Meaning.row?_spec env nodes argument) fun argumentRow => ?_
      split
      · next row =>
        refine Form.Spec.bind _ (leaf_spec env _ _ _) fun applied =>
          Form.Spec.weaken (finish_spec env nodes (Meaning.ofRow resultTy applied) rest)
            fun out values step read rowStep function result held applies => ?_
        obtain ⟨pure, read⟩ := read
        obtain ⟨value, valueHeld, restHeld⟩ := applies
        have argumentRead := rowStep value valueHeld row rfl
        refine step (function value) result (Meaning.ofRow_denotes resultTy applied (function value)
          ((read (function, (value, env)) ?_).trans (by simp only [phrase_eval, Var.get]))) restHeld
        show ((values stored (.arrow argumentTy resultTy)).bind fun head =>
          ((values row argumentTy).bind fun next =>
            (some env).bind fun below => some (next, below)).bind
              fun below => some (head, below)) = _
        rw [held, argumentRead]
        rfl
      · exact Form.Spec.refuse _

end

end RePPL.Inference.Marginal.Affine.Meaning

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
