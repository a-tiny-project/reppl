import RePPL.Ag.Elimination.Affine.Read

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

namespace RePPL.Ag.Elimination.Affine

open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Ag.Elimination.Table
open Problib.Measure.Real (Carrier)
open Problib.Real.Construction.Dedekind (add zero)
open Problib.Analysis.Gaussian (dot dot_nil_left)
open Problib.Real
open RePPL.Functions (realLiteral_zero)
open RePPL.Distributions.GaussianVector
  (appendFn takeAlongFn zerosAlongFn addPaddedFn appendFn_eval takeAlongFn_eval zerosAlongFn_eval
    addPaddedFn_eval dot_addPadded dot_zeros_append dot_take)

variable {context : Ctx}

private theorem bind_some {α β : Type} {option : Option α} {next : α → Option β}
    {result : β} :
    option.bind next = some result ↔
      ∃ value, option = some value ∧ next value = some result := by
  cases option <;> simp

private theorem map_some {α β : Type} {option : Option α} {next : α → β} {result : β} :
    option.map next = some result ↔ ∃ value, option = some value ∧ next value = result := by
  cases option <;> simp

/-- `count` zeros before a list. -/
def zerosThen {scope : Ctx} : Nat → Val scope (.list .real) → Val scope (.list .real)
  | 0, rest => rest
  | count + 1, rest => .listCons (.real 0) (zerosThen count rest)

/-- Coefficients cut to a ruler row's length. -/
def cutEmit (all : Ctx) (count : Nat) :
    Option Nat → Val (all ++ context) (.list .real) →
    Option (Val (all ++ context) (.list .real))
  | none, inner => some inner
  | some ruler, inner =>
      (rowVar all count ruler (.list Ruler)).map fun found =>
        (Phrase.app (.app takeAlongFn (.var found)) inner : Val (all ++ context) (.list .real))

/-- Coefficients after one zero for each entry of a ruler row. -/
def skipEmit (all : Ctx) (count : Nat) :
    Option Nat → Val (all ++ context) (.list .real) →
    Option (Val (all ++ context) (.list .real))
  | none, inner => some inner
  | some ruler, inner =>
      (rowVar all count ruler (.list Ruler)).map fun found =>
        (Phrase.app (.app appendFn (.app zerosAlongFn (.var found))) inner :
          Val (all ++ context) (.list .real))

/-- A term's coefficients placed over all the nodes. -/
def termEmit (all : Ctx) (count : Nat) (term : Part × Nat) :
    Option (Val (all ++ context) (.list .real)) :=
  (rowVar all count term.2 (.list .real)).bind fun coefficients =>
    (cutEmit all count term.1.cut (zerosThen term.1.taken (.var coefficients))).bind fun within =>
      skipEmit all count term.1.skip within

/-- The padded sum of every term's coefficients. -/
def termsEmit (all : Ctx) (count : Nat) :
    List (Part × Nat) → Option (Val (all ++ context) (.list .real))
  | [] => some .listNil
  | term :: rest =>
      (termEmit all count term).bind fun first =>
        (termsEmit all count rest).map fun others =>
          (Phrase.app (.app addPaddedFn first) others : Val (all ++ context) (.list .real))

def offsetEmit (all : Ctx) (count : Nat) : Option Nat → Option (Val (all ++ context) .real)
  | none => some (.real 0)
  | some row => (rowVar all count row .real).map fun found => .var found

/-- A form as a pair of its offset and its coefficients over all the nodes. -/
def formEmit (all : Ctx) (count : Nat) (form : Form) :
    Option (Val (all ++ context) (.product .real (.list .real))) :=
  (offsetEmit all count form.offset).bind fun offset =>
    (termsEmit all count form.terms).map fun coefficients => .pair offset coefficients

/-- A refusal as a sentence for the person who wrote the term. -/
def Refusal.text : Refusal → String
  | .notRead what =>
      s!"could not read this real as an affine read of the nodes: {what} is not read"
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
def affine? (value : Val (.list .real :: context) .real) :
    Except Refusal (Val context (.product .real (.list .real))) :=
  match read value .start Lowering.start .real .nil Table.empty with
  | .error refusal => .error refusal
  | .ok (meaning, table) =>
      match (formEmit (types table.rows) table.count meaning.asForm).bind fun body =>
        wrap table.rows table.count body with
      | some answer => .ok answer
      | none => .error .notWritten

noncomputable section

/-! ### Purity -/

theorem zerosThen_pure {scope : Ctx} : ∀ (count : Nat) (rest : Val scope (.list .real)),
    Pure (zerosThen count rest) → Pure rest
  | 0, _, pure => pure
  | count + 1, rest, pure => zerosThen_pure count rest (Pure.right pure)

theorem pure_zerosThen {scope : Ctx} : ∀ (count : Nat) (rest : Val scope (.list .real)),
    Pure rest → Pure (zerosThen count rest)
  | 0, _, pure => pure
  | count + 1, rest, pure => Bool.and_eq_true_iff.mpr ⟨rfl, pure_zerosThen count rest pure⟩

theorem cutEmit_pure (all : Ctx) (count : Nat) (cut : Option Nat)
    (inner within : Val (all ++ context) (.list .real))
    (held : cutEmit all count cut inner = some within) (pure : Pure inner) : Pure within := by
  cases cut with
  | none =>
      cases (Option.some.inj held : inner = within)
      exact pure
  | some ruler =>
      obtain ⟨found, -, rfl⟩ := map_some.mp held
      exact Bool.and_eq_true_iff.mpr ⟨rfl, pure⟩

theorem skipEmit_pure (all : Ctx) (count : Nat) (skip : Option Nat)
    (inner body : Val (all ++ context) (.list .real))
    (held : skipEmit all count skip inner = some body) (pure : Pure inner) : Pure body := by
  cases skip with
  | none =>
      cases (Option.some.inj held : inner = body)
      exact pure
  | some ruler =>
      obtain ⟨found, -, rfl⟩ := map_some.mp held
      exact Bool.and_eq_true_iff.mpr ⟨rfl, pure⟩

theorem termEmit_pure (all : Ctx) (count : Nat) (term : Part × Nat)
    (body : Val (all ++ context) (.list .real)) (held : termEmit all count term = some body) :
    Pure body := by
  obtain ⟨found, -, rest⟩ := bind_some.mp held
  obtain ⟨within, withinHeld, bodyHeld⟩ := bind_some.mp rest
  exact skipEmit_pure all count _ within body bodyHeld
    (cutEmit_pure all count _ _ within withinHeld (pure_zerosThen _ _ rfl))

theorem termsEmit_pure (all : Ctx) (count : Nat) :
    ∀ (terms : List (Part × Nat)) (body : Val (all ++ context) (.list .real)),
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
    (body : Val (all ++ context) (.product .real (.list .real)))
    (held : formEmit all count form = some body) : Pure body := by
  obtain ⟨offset, offsetHeld, rest⟩ := bind_some.mp held
  obtain ⟨coefficients, coefficientsHeld, rfl⟩ := map_some.mp rest
  refine Bool.and_eq_true_iff.mpr
    ⟨?_, termsEmit_pure all count form.terms coefficients coefficientsHeld⟩
  cases found : form.offset with
  | none =>
      rw [found] at offsetHeld
      cases (Option.some.inj offsetHeld : Phrase.real 0 = offset)
      rfl
  | some row =>
      rw [found] at offsetHeld
      obtain ⟨offsetVar, -, rfl⟩ := map_some.mp offsetHeld
      rfl

/-- The answer is in the evaluated fragment. -/
theorem affine_pure (value : Val (.list .real :: context) .real)
    (answer : Val context (.product .real (.list .real))) (held : affine? value = .ok answer) :
    Pure answer := by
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

/-! ### Values -/

/-- `count` zeros before a list of reals. -/
def zerosBefore (count : Nat) (list : List Carrier) : List Carrier :=
  List.replicate count zero ++ list

theorem zerosThen_eval {scope : Ctx} (ρ : Env base scope) :
    ∀ (count : Nat) (rest : Val scope (.list .real)) (pure : Pure (zerosThen count rest)),
      (zerosThen count rest).eval base pure ρ =
        zerosBefore count (rest.eval base (zerosThen_pure count rest pure) ρ)
  | 0, _, _ => rfl
  | count + 1, rest, pure =>
      (congrArg (fun (list : List Carrier) => base.realLiteral 0 :: list)
        (zerosThen_eval ρ count rest (Pure.right pure))).trans (by
          rw [realLiteral_zero]
          rfl)

theorem cutEmit_dot (all : Ctx) (count : Nat) (ρ : Env base (all ++ context))
    (cut : Option Nat) (inner within : Val (all ++ context) (.list .real))
    (held : cutEmit all count cut inner = some within) (pure : Pure within) :
    ∃ innerPure : Pure inner, ∀ past block : List Carrier,
      cutTo (lookup all count ρ) past cut = some block →
      dot (within.eval base pure ρ) past = dot (inner.eval base innerPure ρ) block := by
  cases cut with
  | none =>
      cases (Option.some.inj held : inner = within)
      exact ⟨pure, fun past block same => by
        cases (Option.some.inj same : past = block)
        rfl⟩
  | some ruler =>
      obtain ⟨found, foundHeld, rfl⟩ := map_some.mp held
      refine ⟨Pure.right pure, fun past block same => ?_⟩
      have read : (lookup all count ρ ruler (.list Ruler)).map
          (fun (lengths : List (Ruler.denote base)) => past.take lengths.length) =
          some block := same
      rw [lookup_of_rowVar ρ foundHeld] at read
      cases (Option.some.inj read : past.take (found.get base ρ).length = block)
      simp only [Phrase.eval]
      rw [takeAlongFn_eval]
      exact (dot_take _ _ _).symm

theorem skipEmit_dot (all : Ctx) (count : Nat) (ρ : Env base (all ++ context))
    (nodes : List Carrier) (skip : Option Nat) (inner body : Val (all ++ context) (.list .real))
    (held : skipEmit all count skip inner = some body) (pure : Pure body) :
    ∃ innerPure : Pure inner, ∀ past : List Carrier,
      skipped (lookup all count ρ) nodes skip = some past →
      dot (body.eval base pure ρ) nodes = dot (inner.eval base innerPure ρ) past := by
  cases skip with
  | none =>
      cases (Option.some.inj held : inner = body)
      exact ⟨pure, fun past same => by
        cases (Option.some.inj same : nodes = past)
        rfl⟩
  | some ruler =>
      obtain ⟨found, foundHeld, rfl⟩ := map_some.mp held
      refine ⟨Pure.right pure, fun past same => ?_⟩
      have read : (lookup all count ρ ruler (.list Ruler)).map
          (fun (lengths : List (Ruler.denote base)) => nodes.drop lengths.length) =
          some past := same
      rw [lookup_of_rowVar ρ foundHeld] at read
      cases (Option.some.inj read : nodes.drop (found.get base ρ).length = past)
      simp only [Phrase.eval]
      rw [appendFn_eval, zerosAlongFn_eval, dot_zeros_append]

/-- A term's emitted coefficients against all the nodes are its coefficients
against the nodes its part reads. -/
theorem termEmit_dot (all : Ctx) (count : Nat) (ρ : Env base (all ++ context))
    (nodes : List Carrier) (term : Part × Nat) (body : Val (all ++ context) (.list .real))
    (held : termEmit all count term = some body) (pure : Pure body)
    (coefficients slice : List Carrier)
    (rowHeld : lookup all count ρ term.2 (.list .real) = some coefficients)
    (sliceHeld : term.1.slice (lookup all count ρ) nodes = some slice) :
    dot (body.eval base pure ρ) nodes = dot coefficients slice := by
  obtain ⟨found, foundHeld, rest⟩ := bind_some.mp held
  obtain ⟨within, withinHeld, bodyHeld⟩ := bind_some.mp rest
  obtain ⟨block, blockHeld, rfl⟩ := map_some.mp sliceHeld
  obtain ⟨past, pastHeld, cutHeld⟩ := bind_some.mp blockHeld
  obtain ⟨withinPure, skipLaw⟩ := skipEmit_dot all count ρ nodes _ within body bodyHeld pure
  obtain ⟨innerPure, cutLaw⟩ := cutEmit_dot all count ρ _ _ within withinHeld withinPure
  rw [skipLaw past pastHeld, cutLaw past block cutHeld, zerosThen_eval]
  unfold zerosBefore
  rw [dot_zeros_append]
  have same : found.get base ρ = coefficients :=
    Option.some.inj ((lookup_of_rowVar ρ foundHeld).symm.trans rowHeld)
  rw [← same]
  rfl

theorem termsEmit_dot (all : Ctx) (count : Nat) (ρ : Env base (all ++ context))
    (nodes : List Carrier) :
    ∀ (terms : List (Part × Nat)) (body : Val (all ++ context) (.list .real)),
      termsEmit all count terms = some body → ∀ (pure : Pure body) (sum : Carrier),
      termsDenote (lookup all count ρ) nodes terms sum → dot (body.eval base pure ρ) nodes = sum
  | [], body, held, pure, sum, denotes => by
      cases (Option.some.inj held : Phrase.listNil = body)
      show dot [] nodes = sum
      rw [dot_nil_left]
      exact (denotes : sum = zero).symm
  | term :: rest, body, held, pure, sum, denotes => by
      rw [termsEmit] at held
      obtain ⟨first, firstHeld, others⟩ := bind_some.mp held
      obtain ⟨second, secondHeld, rfl⟩ := map_some.mp others
      obtain ⟨coefficients, slice, restSum, rowHeld, sliceHeld, restHeld, rfl⟩ := denotes
      simp only [Phrase.eval]
      rw [addPaddedFn_eval, dot_addPadded,
        termEmit_dot all count ρ nodes term first firstHeld _ coefficients slice rowHeld sliceHeld,
        termsEmit_dot all count ρ nodes rest second secondHeld _ restSum restHeld]

theorem offsetEmit_eval (all : Ctx) (count : Nat) (ρ : Env base (all ++ context)) :
    ∀ (offset : Option Nat) (body : Val (all ++ context) .real),
      offsetEmit all count offset = some body → ∀ (pure : Pure body) (real : Carrier),
      offsetDenotes (lookup all count ρ) offset real → body.eval base pure ρ = real
  | none, body, held, pure, real, denotes => by
      cases (Option.some.inj held : Phrase.real 0 = body)
      show base.realLiteral 0 = real
      rw [realLiteral_zero]
      exact (denotes : real = zero).symm
  | some row, body, held, pure, real, denotes => by
      obtain ⟨found, foundHeld, rfl⟩ := map_some.mp held
      exact Option.some.inj ((lookup_of_rowVar ρ foundHeld).symm.trans denotes)

/-- An emitted form's pair is the form's real: its offset plus its
coefficients against all the nodes. -/
theorem formEmit_eval (all : Ctx) (count : Nat) (ρ : Env base (all ++ context))
    (nodes : List Carrier) (form : Form)
    (body : Val (all ++ context) (.product .real (.list .real)))
    (held : formEmit all count form = some body) (pure : Pure body) (real : Carrier)
    (denotes : form.Denotes (lookup all count ρ) nodes real) :
    real = add (body.eval base pure ρ).1 (dot (body.eval base pure ρ).2 nodes) := by
  obtain ⟨offset, offsetHeld, rest⟩ := bind_some.mp held
  obtain ⟨coefficients, coefficientsHeld, rfl⟩ := map_some.mp rest
  obtain ⟨offsetReal, sum, offsetDenoted, sumDenoted, rfl⟩ := denotes
  show add offsetReal sum = add (offset.eval base (Pure.left pure) ρ)
    (dot (coefficients.eval base (Pure.right pure) ρ) nodes)
  rw [offsetEmit_eval all count ρ form.offset offset offsetHeld _ offsetReal offsetDenoted,
    termsEmit_dot all count ρ nodes form.terms coefficients coefficientsHeld _ sum sumDenoted]

/-- A read real is the answer's offset plus its coefficients against the
nodes, at every list of nodes. -/
theorem affine_eval (env : Env base context) (nodes : List Carrier)
    (value : Val (.list .real :: context) .real)
    (answer : Val context (.product .real (.list .real))) (held : affine? value = .ok answer)
    (pure : Pure value) (answerPure : Pure answer) :
    value.eval base pure (nodes, env) =
      add (answer.eval base answerPure env).1 (dot (answer.eval base answerPure env).2 nodes) := by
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
      have law := read_spec env nodes value .start Lowering.start .real .nil Table.empty
        meaning table ran
      have reads := law.2 (reading table ρ) ⟨ρ, valued, fun _ _ _ read => read⟩
      have denotes := Meaning.asForm_denotes meaning _
        (Reads.value reads (nodes, env) pure rfl (Lowering.start_agrees _ env nodes))
      exact formEmit_eval (types table.rows) table.count ρ nodes meaning.asForm body bodyHeld
        bodyPure _ denotes
    · cases held

end

end RePPL.Ag.Elimination.Affine
