module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Marginal.Affine.Read
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # An affine read as a term

`affine?` reads a real over a list of nodes and answers a term over the
context alone: a pair of an offset and a list of coefficients. The term binds
the table's rows as `let`s, then states the offset and, for each term of the
form read, its coefficients placed over all the nodes.

- `affine_eval`: where `affine?` answers and the real is pure, the real is the
  offset plus the coefficients against the nodes, at every list of nodes.
- `affine_pure`: the answer is in the evaluated fragment.
-/

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Affine.Emit

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base
open RePPL.Inference.Marginal.Affine.Table
open Probability.Measure.Real (Carrier)
open Probability.Real.Construction.Dedekind (add zero)
open Probability.Analysis.Gaussian (dot dot_nil_left)
open Probability.Real
open RePPL.Distributions.Functions.List (rat_zero realList reals reals_realList appendFn takeAlongFn appendFn_eval
  takeAlongFn_eval)
open RePPL.Ch.Surface.Derived.ListLaw (denoteDecode denoteDecode_encode)
open RePPL.Ch.Surface.Derived.List (consValue_pure_iff)
open Distributions.GaussianVector.Update (zerosAlongFn addPaddedFn zerosAlongFn_eval
  addPaddedFn_eval dot_addPadded dot_zeros_append dot_take)

variable {context : Ctx}

private theorem bind_some {α β : Type} {option : Option α} {next : α → Option β} {result : β} :
    option.bind next = some result ↔ ∃ value, option = some value ∧ next value = some result := by
  cases option <;> simp

private theorem map_some {α β : Type} {option : Option α} {next : α → β} {result : β} :
    option.map next = some result ↔ ∃ value, option = some value ∧ next value = result := by
  cases option <;> simp

/-- `count` zeros before a list. -/
def zerosThen {scope : Ctx} : Nat → Val scope (.list (.real .all)) → Val scope (.list (.real .all))
  | 0, rest => rest
  | count + 1, rest => ch% 0 :: zerosThen count rest

/-- Coefficients cut to a ruler row's length. -/
def cutEmit (all : Ctx) (count : Nat) :
    Option Nat →
      Val (all ++ context) (.list (.real .all)) →
      Option (Val (all ++ context) (.list (.real .all)))
  | none, inner => some inner
  | some ruler, inner =>
      (rowVar all count ruler (.list Form.Ruler)).map fun found =>
        let row : Val (all ++ context) (.list Form.Ruler) := .var found
        ch% (takeAlongFn : List Form.Ruler → List ℝ → List ℝ) row inner

/-- Coefficients after one zero for each entry of a ruler row. -/
def skipEmit (all : Ctx) (count : Nat) :
    Option Nat →
      Val (all ++ context) (.list (.real .all)) →
      Option (Val (all ++ context) (.list (.real .all)))
  | none, inner => some inner
  | some ruler, inner =>
      (rowVar all count ruler (.list Form.Ruler)).map fun found =>
        let row : Val (all ++ context) (.list Form.Ruler) := .var found
        ch% (appendFn : List ℝ → List ℝ → List ℝ) ((zerosAlongFn : List Form.Ruler → List ℝ) row) inner

/-- A term's coefficients placed over all the nodes. -/
def termEmit (all : Ctx) (count : Nat) (term : Form.Part × Nat) :
    Option (Val (all ++ context) (.list (.real .all))) :=
  (rowVar all count term.2 (.list (.real .all))).bind fun coefficients =>
    (cutEmit all count term.1.cut (zerosThen term.1.taken (.var coefficients))).bind fun within =>
      skipEmit all count term.1.skip within

/-- The padded sum of every term's coefficients. -/
def termsEmit (all : Ctx) (count : Nat) :
    List (Form.Part × Nat) → Option (Val (all ++ context) (.list (.real .all)))
  | [] => some (ch% [])
  | term :: rest =>
      (termEmit all count term).bind fun first =>
        (termsEmit all count rest).map fun (others : Val (all ++ context) (.list (.real .all))) =>
          (ch% (addPaddedFn : List ℝ → List ℝ → List ℝ) first others : Val (all ++ context)
            (.list (.real .all)))

def offsetEmit (all : Ctx) (count : Nat) : Option Nat → Option (Val (all ++ context) (.real .all))
  | none => some (ch% 0)
  | some row => (rowVar all count row (.real .all)).map fun found => .var found

/-- A form as a pair of its offset and its coefficients over all the nodes. -/
def formEmit (all : Ctx) (count : Nat) (form : Form) :
    Option (Val (all ++ context) (.product (.real .all) (.list (.real .all)))) :=
  (offsetEmit all count form.offset).bind fun offset =>
    (termsEmit all count form.terms).map
      fun (coefficients : Val (all ++ context) (.list (.real .all))) =>
        (ch% (offset, coefficients) : Val (all ++ context)
          (.product (.real .all) (.list (.real .all))))

/-- A refusal as a sentence for the person who wrote the term. -/
def _root_.RePPL.Inference.Marginal.Affine.Form.Refusal.text : Form.Refusal → String
  | .notRead what => s!"could not read this real as an affine read of the nodes: {what} is not read"
  | .notZeroFilled wanted =>
      "could not verify that the empty branch of this list read is its cons branch with " ++
        s!"the entries at zero; write the empty branch as {wanted}"
  | .notWritten =>
      "read this real as an affine read of the nodes, but could not write the answer: a row " ++
        "reference could not be resolved at its required type. This is a defect of the " ++
        "reader, not of the term; please report this term"

/-- A real over a list of nodes as an offset and coefficients over the context
alone, or why it is not read. A read whose answer cannot be written is refused
as `notWritten`, never answered. -/
def affine? (value : Val (.list (.real .all) :: context) (.real .all)) :
    Except Form.Refusal (Val context (.product (.real .all) (.list (.real .all)))) :=
  match Read.read value .start Meaning.Lowering.start (.real .all) .nil Table.empty with
  | .error refusal => .error refusal
  | .ok (meaning, table) =>
      match (formEmit (types table.rows) table.count meaning.asForm).bind fun body =>
        wrap table.rows table.count body with
      | some answer => .ok answer
      | none => .error .notWritten

/-! ### A value with a row -/

/-- The refusal of a value whose meaning has no row. -/
def rowRefusal : Form.Refusal := .notRead "a value with no row, which reads the nodes,"

/-- A meaning's row, as a meaning holding it, or `refusal` when it has none. -/
def rowMeaning {ty : Ty} (refusal : Form.Refusal) (meaning : Meaning ty) :
    Form.M context (Meaning ty) := do
  let found ← meaning.row?
  match found with
  | some row => pure (.held row)
  | none => Form.refuse refusal

/-- A held row as a term over the context alone: the table's rows bound as
`let`s, then the row. -/
def rowAnswer {ty : Ty} (meaning : Meaning ty) (table : Table context) :
    Except Form.Refusal (Val context ty) :=
  match meaning with
  | .held row =>
      match ((rowVar (types table.rows) table.count row ty).map fun found => Phrase.var found).bind
          fun body => wrap table.rows table.count body with
      | some answer => .ok answer
      | none => .error .notWritten
  | _ => .error .notWritten

/-- A value over a list of nodes whose meaning has a row, as a term over the
context alone, or why it is not read. -/
def rowRead? {ty : Ty} (value : Val (.list (.real .all) :: context) ty) :
    Except Form.Refusal (Val context ty) :=
  match (Read.read value .start Meaning.Lowering.start ty .nil >>= rowMeaning rowRefusal) Table.empty with
  | .error refusal => .error refusal
  | .ok (meaning, table) => rowAnswer meaning table

noncomputable section

/-! ### Purity -/

theorem zerosThen_pure {scope : Ctx} :
    ∀ (count : Nat) (rest : Val scope (.list (.real .all))), Pure (zerosThen count rest) → Pure rest
  | 0, _, pure => pure
  | count + 1, rest, pure => zerosThen_pure count rest ((consValue_pure_iff _ _).mp pure).2

theorem pure_zerosThen {scope : Ctx} :
    ∀ (count : Nat) (rest : Val scope (.list (.real .all))), Pure rest → Pure (zerosThen count rest)
  | 0, _, pure => pure
  | count + 1, rest, pure => (consValue_pure_iff _ _).mpr ⟨rfl, pure_zerosThen count rest pure⟩

theorem cutEmit_pure (all : Ctx) (count : Nat) (cut : Option Nat)
    (inner within : Val (all ++ context) (.list (.real .all)))
    (held : cutEmit all count cut inner = some within) (pure : Pure inner) : Pure within := by
  cases cut with
  | none =>
      cases (Option.some.inj held : inner = within)
      exact pure
  | some ruler =>
      obtain ⟨found, -, rfl⟩ := map_some.mp held
      exact Bool.and_eq_true_iff.mpr ⟨rfl, pure⟩

theorem skipEmit_pure (all : Ctx) (count : Nat) (skip : Option Nat)
    (inner body : Val (all ++ context) (.list (.real .all)))
    (held : skipEmit all count skip inner = some body) (pure : Pure inner) : Pure body := by
  cases skip with
  | none =>
      cases (Option.some.inj held : inner = body)
      exact pure
  | some ruler =>
      obtain ⟨found, -, rfl⟩ := map_some.mp held
      exact Bool.and_eq_true_iff.mpr ⟨rfl, pure⟩

theorem termEmit_pure (all : Ctx) (count : Nat) (term : Form.Part × Nat)
    (body : Val (all ++ context) (.list (.real .all)))
    (held : termEmit all count term = some body) : Pure body := by
  obtain ⟨found, -, rest⟩ := bind_some.mp held
  obtain ⟨within, withinHeld, bodyHeld⟩ := bind_some.mp rest
  exact skipEmit_pure all count _ within body bodyHeld
    (cutEmit_pure all count _ _ within withinHeld (pure_zerosThen _ _ rfl))

theorem termsEmit_pure (all : Ctx) (count : Nat) :
    ∀ (terms : List (Form.Part × Nat)) (body : Val (all ++ context) (.list (.real .all))),
      termsEmit all count terms = some body → Pure body
  | [], body, held => by
      cases (Option.some.inj held : Phrase.listNil = body)
      rfl
  | term :: rest, body, held => by
      rw [termsEmit] at held
      obtain ⟨first, firstHeld, others⟩ := bind_some.mp held
      obtain ⟨second, secondHeld, rfl⟩ := map_some.mp others
      exact Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨rfl, termEmit_pure all count term first firstHeld⟩,
          termsEmit_pure all count rest second secondHeld⟩

theorem formEmit_pure (all : Ctx) (count : Nat) (form : Form)
    (body : Val (all ++ context) (.product (.real .all) (.list (.real .all))))
    (held : formEmit all count form = some body) : Pure body := by
  obtain ⟨offset, offsetHeld, rest⟩ := bind_some.mp held
  obtain ⟨coefficients, coefficientsHeld, rfl⟩ := map_some.mp rest
  refine Bool.and_eq_true_iff.mpr
    ⟨?_, termsEmit_pure all count form.terms coefficients coefficientsHeld⟩
  cases found : form.offset with
  | none =>
      rw [found] at offsetHeld
      cases (Option.some.inj offsetHeld : Phrase.rat .all ⟨0, rfl⟩ = offset)
      rfl
  | some row =>
      rw [found] at offsetHeld
      obtain ⟨offsetVar, -, rfl⟩ := map_some.mp offsetHeld
      rfl

/-- The answer is in the evaluated fragment. -/
theorem affine_pure (value : Val (.list (.real .all) :: context) (.real .all))
    (answer : Val context (.product (.real .all) (.list (.real .all))))
    (held : affine? value = .ok answer) : Pure answer := by
  unfold affine? at held
  split at held
  · cases held
  · next meaning table ran =>
    split at held
    · next emitted found =>
      cases held
      obtain ⟨body, bodyHeld, wrapped⟩ := bind_some.mp found
      exact wrap_pure table.rows table.count body answer wrapped rfl
        (formEmit_pure _ _ _ body bodyHeld)
    · cases held

/-- A row the reader answers at a total type is in the evaluated fragment. -/
theorem rowRead_pure {ty : Ty} (value : Val (.list (.real .all) :: context) ty)
    (answer : Val context ty) (held : rowRead? value = .ok answer) (total : ty.total = true) :
    Pure answer := by
  unfold rowRead? at held
  split at held
  · cases held
  · next meaning table ran =>
    unfold rowAnswer at held
    split at held
    · split at held
      · next _ found =>
        cases held
        obtain ⟨body, bodyHeld, wrapped⟩ := bind_some.mp found
        obtain ⟨boundVar, -, rfl⟩ := map_some.mp bodyHeld
        exact wrap_pure table.rows table.count _ answer wrapped total total
      · cases held
    · cases held

/-! ### Values -/

/-- `count` zeros before a list of reals. -/
def zerosBefore (count : Nat) (list : List Carrier) : List Carrier :=
  List.replicate count zero ++ list

theorem reals_appendFn {scope : Ctx} (ρ : Env base scope)
    (pure : Pure (appendFn (c := scope) (α := .real .all)))
    (front back : (Ty.list (.real .all)).denote base) :
    reals ((appendFn (c := scope) (α := .real .all)).eval base pure ρ front back) =
      reals front ++ reals back := by
  unfold reals
  rw [appendFn_eval, List.map_append]

theorem zerosThen_eval {scope : Ctx} (ρ : Env base scope) :
    ∀ (count : Nat) (rest : Val scope (.list (.real .all))) (pure : Pure (zerosThen count rest)),
      reals ((zerosThen count rest).eval base pure ρ) =
        zerosBefore count (reals (rest.eval base (zerosThen_pure count rest pure) ρ))
  | 0, _, _ => rfl
  | count + 1, rest, pure => by
      have below := zerosThen_eval ρ count rest ((consValue_pure_iff _ _).mp pure).2
      show reals ((Surface.Derived.List.consValue _ (zerosThen count rest)).eval base pure ρ) = _
      rw [Surface.Derived.ListLaw.eval_consValue base pure ρ]
      unfold reals at below ⊢
      rw [denoteDecode_encode, List.map_cons, below]
      simp only [phrase_eval, LiteralForm.denote]
      unfold zerosBefore
      rw [rat_zero]
      rfl

theorem cutEmit_dot (all : Ctx) (count : Nat) (ρ : Env base (all ++ context)) (cut : Option Nat)
    (inner within : Val (all ++ context) (.list (.real .all)))
    (held : cutEmit all count cut inner = some within) (pure : Pure within) :
    ∃ innerPure : Pure inner,
      ∀ past block : List Carrier,
        Form.cutTo (lookup all count ρ) past cut = some block →
          dot (reals (within.eval base pure ρ)) past =
            dot (reals (inner.eval base innerPure ρ)) block := by
  cases cut with
  | none =>
      cases (Option.some.inj held : inner = within)
      exact ⟨pure, fun past block same => by
        cases (Option.some.inj same : past = block)
        rfl⟩
  | some ruler =>
      obtain ⟨found, foundHeld, rfl⟩ := map_some.mp held
      refine ⟨Pure.right pure, fun past block same => ?_⟩
      have read : (lookup all count ρ ruler (.list Form.Ruler)).map
            (fun (lengths : (Ty.list Form.Ruler).denote base) =>
              past.take (denoteDecode base Form.Ruler lengths).length) = some block := same
      rw [lookup_of_rowVar ρ foundHeld] at read
      cases (Option.some.inj read :
        past.take (denoteDecode base Form.Ruler (found.get base ρ)).length = block)
      simp only [phrase_eval]
      unfold reals
      rw [takeAlongFn_eval, List.map_take]
      exact (dot_take _ _ _).symm

theorem skipEmit_dot (all : Ctx) (count : Nat) (ρ : Env base (all ++ context))
    (nodes : List Carrier) (skip : Option Nat)
    (inner body : Val (all ++ context) (.list (.real .all)))
    (held : skipEmit all count skip inner = some body) (pure : Pure body) :
    ∃ innerPure : Pure inner,
      ∀ past : List Carrier,
        Form.skipped (lookup all count ρ) nodes skip = some past →
          dot (reals (body.eval base pure ρ)) nodes =
            dot (reals (inner.eval base innerPure ρ)) past := by
  cases skip with
  | none =>
      cases (Option.some.inj held : inner = body)
      exact ⟨pure, fun past same => by
        cases (Option.some.inj same : nodes = past)
        rfl⟩
  | some ruler =>
      obtain ⟨found, foundHeld, rfl⟩ := map_some.mp held
      refine ⟨Pure.right pure, fun past same => ?_⟩
      have read : (lookup all count ρ ruler (.list Form.Ruler)).map
            (fun (lengths : (Ty.list Form.Ruler).denote base) =>
              nodes.drop (denoteDecode base Form.Ruler lengths).length) = some past := same
      rw [lookup_of_rowVar ρ foundHeld] at read
      cases (Option.some.inj read :
        nodes.drop (denoteDecode base Form.Ruler (found.get base ρ)).length = past)
      simp only [phrase_eval]
      rw [reals_appendFn, zerosAlongFn_eval, dot_zeros_append]

/-- A term's emitted coefficients against all the nodes are its coefficients
against the nodes its part reads. -/
theorem termEmit_dot (all : Ctx) (count : Nat) (ρ : Env base (all ++ context))
    (nodes : List Carrier) (term : Form.Part × Nat)
    (body : Val (all ++ context) (.list (.real .all))) (held : termEmit all count term = some body)
    (pure : Pure body) (coefficients slice : List Carrier)
    (rowHeld : lookup all count ρ term.2 (.list (.real .all)) = some (realList coefficients))
    (sliceHeld : term.1.slice (lookup all count ρ) nodes = some slice) :
    dot (reals (body.eval base pure ρ)) nodes = dot coefficients slice := by
  obtain ⟨found, foundHeld, rest⟩ := bind_some.mp held
  obtain ⟨within, withinHeld, bodyHeld⟩ := bind_some.mp rest
  obtain ⟨block, blockHeld, rfl⟩ := map_some.mp sliceHeld
  obtain ⟨past, pastHeld, cutHeld⟩ := bind_some.mp blockHeld
  obtain ⟨withinPure, skipLaw⟩ := skipEmit_dot all count ρ nodes _ within body bodyHeld pure
  obtain ⟨innerPure, cutLaw⟩ := cutEmit_dot all count ρ _ _ within withinHeld withinPure
  rw [skipLaw past pastHeld, cutLaw past block cutHeld, zerosThen_eval]
  unfold zerosBefore
  rw [dot_zeros_append]
  have same : found.get base ρ = realList coefficients :=
    Option.some.inj ((lookup_of_rowVar ρ foundHeld).symm.trans rowHeld)
  simp only [phrase_eval]
  rw [same, reals_realList]

theorem termsEmit_dot (all : Ctx) (count : Nat) (ρ : Env base (all ++ context))
    (nodes : List Carrier) :
    ∀ (terms : List (Form.Part × Nat)) (body : Val (all ++ context) (.list (.real .all))),
      termsEmit all count terms = some body →
        ∀ (pure : Pure body) (sum : Carrier),
          Form.termsDenote (lookup all count ρ) nodes terms sum →
            dot (reals (body.eval base pure ρ)) nodes = sum
  | [], body, held, pure, sum, denotes => by
      cases (Option.some.inj held : Phrase.listNil = body)
      show dot (reals (Surface.Derived.List.nilValue.eval base pure ρ)) nodes = sum
      rw [Surface.Derived.ListLaw.eval_nilValue]
      unfold reals
      rw [denoteDecode_encode]
      show dot [] nodes = sum
      rw [dot_nil_left]
      exact (denotes : sum = zero).symm
  | term :: rest, body, held, pure, sum, denotes => by
      rw [termsEmit] at held
      obtain ⟨first, firstHeld, others⟩ := bind_some.mp held
      obtain ⟨second, secondHeld, rfl⟩ := map_some.mp others
      obtain ⟨coefficients, slice, restSum, rowHeld, sliceHeld, restHeld, rfl⟩ := denotes
      simp only [phrase_eval]
      rw [addPaddedFn_eval, dot_addPadded,
        termEmit_dot all count ρ nodes term first firstHeld _ coefficients slice rowHeld sliceHeld,
        termsEmit_dot all count ρ nodes rest second secondHeld _ restSum restHeld]

theorem offsetEmit_eval (all : Ctx) (count : Nat) (ρ : Env base (all ++ context)) :
    ∀ (offset : Option Nat) (body : Val (all ++ context) (.real .all)),
      offsetEmit all count offset = some body →
        ∀ (pure : Pure body) (real : Carrier),
          Form.offsetDenotes (lookup all count ρ) offset real → (body.eval base pure ρ).val = real
  | none, body, held, pure, real, denotes => by
      cases (Option.some.inj held : Phrase.rat .all ⟨0, rfl⟩ = body)
      simp only [phrase_eval, LiteralForm.denote]
      rw [rat_zero]
      exact (denotes : real = zero).symm
  | some row, body, held, pure, real, denotes => by
      obtain ⟨found, foundHeld, rfl⟩ := map_some.mp held
      simp only [phrase_eval]
      exact congrArg Subtype.val
        (Option.some.inj ((lookup_of_rowVar ρ foundHeld).symm.trans denotes))

/-- An emitted form's pair is the form's real: its offset plus its
coefficients against all the nodes. -/
theorem formEmit_eval (all : Ctx) (count : Nat) (ρ : Env base (all ++ context))
    (nodes : List Carrier) (form : Form)
    (body : Val (all ++ context) (.product (.real .all) (.list (.real .all))))
    (held : formEmit all count form = some body) (pure : Pure body) (real : Carrier)
    (denotes : form.Denotes (lookup all count ρ) nodes real) :
    real = add (body.eval base pure ρ).1.val (dot (reals (body.eval base pure ρ).2) nodes) := by
  obtain ⟨offset, offsetHeld, rest⟩ := bind_some.mp held
  obtain ⟨coefficients, coefficientsHeld, rfl⟩ := map_some.mp rest
  obtain ⟨offsetReal, sum, offsetDenoted, sumDenoted, rfl⟩ := denotes
  simp only [phrase_eval]
  show add offsetReal sum =
    add (offset.eval base (Pure.left pure) ρ).val
      (dot (reals (coefficients.eval base (Pure.right pure) ρ)) nodes)
  rw [offsetEmit_eval all count ρ form.offset offset offsetHeld _ offsetReal offsetDenoted,
    termsEmit_dot all count ρ nodes form.terms coefficients coefficientsHeld _ sum sumDenoted]

/-- A read real is the answer's offset plus its coefficients against the
nodes, at every list of nodes. -/
theorem affine_eval (env : Env base context) (nodes : List Carrier)
    (value : Val (.list (.real .all) :: context) (.real .all))
    (answer : Val context (.product (.real .all) (.list (.real .all))))
    (held : affine? value = .ok answer) (pure : Pure value) (answerPure : Pure answer) :
    (value.eval base pure (realList nodes, env)).val =
      add (answer.eval base answerPure env).1.val
        (dot (reals (answer.eval base answerPure env).2) nodes) := by
  unfold affine? at held
  split at held
  · cases held
  · next meaning table ran =>
    split at held
    · next emitted found =>
      cases held
      obtain ⟨body, bodyHeld, wrapped⟩ := bind_some.mp found
      rw [table.counted] at wrapped
      obtain ⟨ρ, bodyPure, valued, same⟩ := wrap_eval env table.rows body answer wrapped answerPure
      rw [same]
      have law := Read.read_spec env nodes value .start Meaning.Lowering.start (.real .all) .nil Table.empty
        meaning table ran
      have reads := law.2 (Form.reading table ρ) ⟨ρ, valued, fun _ _ _ read => read⟩
      have denotes := Meaning.asForm_denotes meaning _
        (Read.Reads.value reads (realList nodes, env) pure rfl (Meaning.Lowering.start_agrees _ env nodes))
      exact formEmit_eval (types table.rows) table.count ρ nodes meaning.asForm body bodyHeld
        bodyPure _ denotes
    · cases held

/-- Where `rowRead?` answers and the value is pure, the value is the answer at
every list of nodes. -/
theorem rowRead_eval (env : Env base context) (nodes : List Carrier) {ty : Ty}
    (value : Val (.list (.real .all) :: context) ty) (answer : Val context ty)
    (held : rowRead? value = .ok answer) (pure : Pure value) (answerPure : Pure answer) :
    value.eval base pure (realList nodes, env) = answer.eval base answerPure env := by
  unfold rowRead? at held
  split at held
  · cases held
  · next meaning table ran =>
    obtain ⟨inner, middle, readRan, rowRan⟩ := Form.M.bind_ok.mp ran
    unfold rowMeaning at rowRan
    obtain ⟨found, grown, foundRan, chosen⟩ := Form.M.bind_ok.mp rowRan
    cases found with
    | none =>
      have absurd : (Except.error rowRefusal : Except Form.Refusal (Meaning ty × Table context)) =
          .ok (meaning, table) := chosen
      cases absurd
    | some row =>
      have same : (Except.ok (Meaning.held row, grown) :
          Except Form.Refusal (Meaning ty × Table context)) = .ok (meaning, table) := chosen
      cases same
      have answered : ((rowVar (types table.rows) table.count row ty).map
          fun found => Phrase.var found).bind (fun body => wrap table.rows table.count body) =
          some answer := by
        revert held
        simp only [rowAnswer]
        cases ((rowVar (types table.rows) table.count row ty).map
            fun found => Phrase.var found).bind (fun body => wrap table.rows table.count body) with
        | none => intro held; cases held
        | some made => intro held; cases held; rfl
      obtain ⟨body, bodyHeld, wrapped⟩ := bind_some.mp answered
      obtain ⟨var, varHeld, made⟩ := map_some.mp bodyHeld
      subst made
      rw [table.counted] at wrapped
      obtain ⟨ρ, bodyPure, valued, same⟩ := wrap_eval env table.rows _ answer wrapped answerPure
      rw [same]
      have above : Form.Above env table (Form.reading table ρ) := ⟨ρ, valued, fun _ _ _ read => read⟩
      have rowLaw := Meaning.row?_spec env nodes inner middle (some row) table foundRan
      have law := Read.read_spec env nodes value .start Meaning.Lowering.start ty .nil Table.empty inner
        middle readRan
      have reads := law.2 (Form.reading table ρ) (rowLaw.1 _ above)
      have denotes :=
        Read.Reads.value reads (realList nodes, env) pure rfl (Meaning.Lowering.start_agrees _ env nodes)
      have stored := rowLaw.2 _ above _ denotes row rfl
      simp only [phrase_eval]
      exact (Option.some.inj ((lookup_of_rowVar ρ varHeld).symm.trans stored)).symm

end

end RePPL.Inference.Marginal.Affine.Emit

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
