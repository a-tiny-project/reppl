module
import RePPL.Ch.Syntax.EvalSimp
import RePPL.Ch.Surface

public import RePPL.Inference.Circuits.Discrete.Table
public import RePPL.Ch.Meaning.Retry.Threshold
public import RePPL.Inference.Exact.Enumerate.Universe
public import RePPL.Ch.Surface.Derived.ListLaw
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Circuits.Discrete.Value

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference.KnowledgeCompilation
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Syntax.Binding RePPL.Ch.Carrier.Space
open RePPL.Ch.Meaning.Retry.Threshold (trueMass falseMass)

/-- The type of a count. -/
abbrev Weight : Ty := .real .nonneg

/-- A pure value with its evidence. -/
structure Term (context : Ctx) (ty : Ty) where
  value : Val context ty
  pure : Core.Pure value

namespace Term

variable {context : Ctx} {ty : Ty}

noncomputable def eval (term : Term context ty) (input : Env base context) : ty.denote base :=
  term.value.eval base term.pure input

def rat (value : Domain.RatIn .nonneg) : Term context Weight :=
  ⟨ch% value, rfl⟩

def zero : Term context Weight := ⟨ch% (0 : ℝ≥0), rfl⟩

def one : Term context Weight := ⟨ch% (1 : ℝ≥0), rfl⟩

def add (left right : Term context Weight) : Term context Weight :=
  ⟨ch% left.value + right.value,
    by simpa [Core.Pure, Phrase.admitted] using And.intro left.pure right.pure⟩

def mul (left right : Term context Weight) : Term context Weight :=
  ⟨ch% left.value * right.value,
    by simpa [Core.Pure, Phrase.admitted] using And.intro left.pure right.pure⟩

theorem add_eval (left right : Term context Weight) (input : Env base context) :
    (add left right).eval input = NNReal.add (left.eval input) (right.eval input) := by
  simp only [eval, add, phrase_eval, BinaryOp.eval]
  rfl

theorem mul_eval (left right : Term context Weight) (input : Env base context) :
    (mul left right).eval input = NNReal.mul (left.eval input) (right.eval input) := by
  simp only [eval, mul, phrase_eval, BinaryOp.eval]
  rfl

theorem zero_eval (input : Env base context) : (zero (context := context)).eval input = NNReal.zero := by
  simp only [eval, zero, phrase_eval]
  exact NNReal.ofRat_zero

theorem one_eval (input : Env base context) : (one (context := context)).eval input = NNReal.one := by
  simp only [eval, one, phrase_eval]
  exact NNReal.ofRat_one

end Term

namespace Term

variable {context : Ctx} {ty : Ty}

/-- A value read in a context that extends its own. -/
def rename {target : Ctx} (term : Term context ty) (contextMap : Renaming context target) :
    Term target ty :=
  ⟨term.value.rename contextMap, (Phrase.admitted_rename term.value contextMap).trans term.pure⟩

theorem rename_eval {target : Ctx} (term : Term context ty) (contextMap : Renaming context target)
    (input : Env base target) :
    (term.rename contextMap).eval input = term.eval (contextMap.eval base input) := by
  exact congrFun (Phrase.eval_rename base term.value contextMap (term.rename contextMap).pure) input

end Term

namespace Term

variable {context : Ctx} {ty : Ty}

def interval (bound : Var context (.real .unitInterval)) : Term context (.real .unitInterval) :=
  ⟨ch% bound, rfl⟩

def weight (bound : Var context Weight) : Term context Weight :=
  ⟨ch% bound, rfl⟩

def flag (bound : Var context .bool) : Term context .bool :=
  ⟨ch% bound, rfl⟩

theorem interval_eval (bound : Var context (.real .unitInterval)) (input : Env base context) :
    (interval bound).eval input = bound.get base input := by
  simp only [eval, interval, phrase_eval]

theorem weight_eval (bound : Var context Weight) (input : Env base context) :
    (weight bound).eval input = bound.get base input := by
  simp only [eval, weight, phrase_eval]

theorem flag_eval (bound : Var context .bool) (input : Env base context) :
    (flag bound).eval input = bound.get base input := by
  simp only [eval, flag, phrase_eval]

def choose (condition : Term context .bool) (high low : Term context ty) : Term context ty :=
  ⟨ch% if condition.value then high.value else low.value,
    by simpa [Core.Pure, Phrase.admitted, condition.pure, high.pure] using low.pure⟩

theorem choose_eval (condition : Term context .bool) (high low : Term context ty)
    (input : Env base context) :
    (choose condition high low).eval input =
      cond (condition.eval input) (high.eval input) (low.eval input) := by
  simp only [eval, choose, phrase_eval]
  generalize Phrase.eval base condition.value _ input = held
  cases held <;> rfl

end Term

/-! ### Input weights -/

variable {outer : Ctx}

/-- The Boolean variable at an outer position, when that position holds a Boolean. -/
def boundaryVar : (outer : Ctx) → Nat → Option (Var outer .bool)
  | [], _ => none
  | .bool :: _, 0 => some .head
  | _ :: _, 0 => none
  | _ :: rest, position + 1 => (boundaryVar rest position).map .tail

theorem boundaryTarget_eq : (outer : Ctx) → (environment : Env base outer) → (position : Nat) →
    Run.boundaryTarget outer environment position =
      match boundaryVar outer position with
      | some bound => bound.get base environment
      | none => false
  | [], _, _ => rfl
  | ty :: rest, environment, 0 => by cases ty <;> rfl
  | _ :: rest, environment, position + 1 => by
      rw [Run.boundaryTarget, boundaryTarget_eq rest environment.2 position, boundaryVar]
      cases boundaryVar rest position <;> rfl

/-- A threshold as a value. -/
def cut : Domain.RatIn .unitInterval ⊕ Var outer (.real .unitInterval) →
    Term outer (.real .unitInterval)
  | .inl given => ⟨ch% given, rfl⟩
  | .inr bound => .interval bound

/-- The false and true weights of one input, as values over the fragment's context. -/
def inputTerms : Run.Input outer → Term outer Weight × Term outer Weight
  | .draw threshold =>
      (⟨falseMass (cut threshold).value,
          RePPL.Ch.Meaning.Retry.Threshold.falseMass_pure _ (cut threshold).pure⟩,
        ⟨trueMass (cut threshold).value,
          by simpa [trueMass, Core.Pure, Phrase.admitted] using (cut threshold).pure⟩)
  | .leaf (.inl given) => (.one, .rat given)
  | .leaf (.inr bound) => (.one, .weight bound)
  | .boundary position =>
      match boundaryVar outer position with
      | some bound => (.choose (.flag bound) .zero .one, .choose (.flag bound) .one .zero)
      | none => (.one, .zero)

theorem inputTerms_eval (input : Run.Input outer) (environment : Env base outer) :
    (ENNReal.finite ((inputTerms input).1.eval environment),
      ENNReal.finite ((inputTerms input).2.eval environment)) = input.weights environment := by
  cases input with
  | draw threshold =>
      have masses : ∀ point : Term outer (.real .unitInterval),
          (ENNReal.finite ((falseMass point.value).eval base
              (RePPL.Ch.Meaning.Retry.Threshold.falseMass_pure _ point.pure) environment),
            ENNReal.finite ((trueMass point.value).eval base
              (by simpa [trueMass, Core.Pure, Phrase.admitted] using point.pure) environment)) =
            (Run.thresholdLaw (point.eval environment) (Set.singleton false),
              Run.thresholdLaw (point.eval environment) (Set.singleton true)) := fun point =>
        Prod.ext
          (RePPL.Ch.Meaning.Retry.Threshold.falseMass_eval point.value point.pure _ environment)
          (RePPL.Ch.Meaning.Retry.Threshold.trueMass_eval point.value point.pure _ environment)
      cases threshold with
      | inl given =>
          refine (masses (cut (.inl given))).trans ?_
          have point : (cut (outer := outer) (.inl given)).eval environment =
              Carrier.Uniform.intervalLiteral given := by
            simp only [cut, Term.eval, phrase_eval]
            rfl
          rw [point]
          rfl
      | inr bound =>
          refine (masses (cut (.inr bound))).trans ?_
          simp only [cut, Term.interval_eval]
          rfl
  | leaf weight =>
      cases weight with
      | inl given =>
          refine Prod.ext (congrArg ENNReal.finite (Term.one_eval environment)) ?_
          simp only [inputTerms, Term.rat, Term.eval, phrase_eval]
          rfl
      | inr bound =>
          simp only [inputTerms, Term.one_eval, Term.weight_eval]
          rfl
  | boundary position =>
      simp only [inputTerms, Run.Input.weights]
      rw [boundaryTarget_eq]
      cases boundaryVar outer position with
      | none =>
          simp only [Term.one_eval, Term.zero_eval]
          rfl
      | some bound =>
          simp only [Term.choose_eval, Term.flag_eval, Term.one_eval, Term.zero_eval]
          cases bound.get base environment <;> rfl

namespace Term

variable {context : Ctx}

def pair {left right : Ty} (first : Term context left) (second : Term context right) :
    Term context (.product left right) :=
  ⟨ch% (first.value, second.value),
    by simpa [Core.Pure, Phrase.admitted, first.pure] using second.pure⟩

theorem pair_eval {left right : Ty} (first : Term context left) (second : Term context right)
    (input : Env base context) :
    (pair first second).eval input = (first.eval input, second.eval input) := by
  simp only [eval, pair, phrase_eval]

def first {left right : Ty} (leftTotal : left.total = true) (rightTotal : right.total = true)
    (both : Term context (.product left right)) : Term context left :=
  ⟨ch% both.value.1,
    by simpa [Core.Pure, Phrase.admitted, leftTotal, rightTotal] using both.pure⟩

def second {left right : Ty} (leftTotal : left.total = true) (rightTotal : right.total = true)
    (both : Term context (.product left right)) : Term context right :=
  ⟨ch% both.value.2,
    by simpa [Core.Pure, Phrase.admitted, leftTotal, rightTotal] using both.pure⟩

theorem first_eval {left right : Ty} (leftTotal : left.total = true)
    (rightTotal : right.total = true) (both : Term context (.product left right))
    (input : Env base context) :
    (first leftTotal rightTotal both).eval input = (both.eval input).1 := by
  simp only [eval, first, phrase_eval]

theorem second_eval {left right : Ty} (leftTotal : left.total = true)
    (rightTotal : right.total = true) (both : Term context (.product left right))
    (input : Env base context) :
    (second leftTotal rightTotal both).eval input = (both.eval input).2 := by
  simp only [eval, second, phrase_eval]

end Term

namespace Term

variable {context : Ctx} {ty : Ty}

def var (total : ty.total = true) (bound : Var context ty) : Term context ty :=
  ⟨ch% bound, by simpa [Core.Pure, Phrase.admitted] using total⟩

theorem var_eval (total : ty.total = true) (bound : Var context ty) (input : Env base context) :
    (var total bound).eval input = bound.get base input := by
  simp only [Term.eval, var, phrase_eval]

def tabulate {shape : Shape} (body : Term (.index shape :: context) ty) :
    Term context (.tensor shape ty) :=
  ⟨ch% ⟨i ↦ body.value⟩, by simpa [Core.Pure, Phrase.admitted] using body.pure⟩

theorem tabulate_eval {shape : Shape} (body : Term (.index shape :: context) ty)
    (input : Env base context) (index : Shape.Index shape) :
    (tabulate body).eval input index = body.eval (index, input) := by
  simp only [Term.eval, tabulate, phrase_eval]

def read {shape : Shape} (tensor : Term context (.tensor shape ty))
    (index : Term context (.index shape)) : Term context ty :=
  ⟨ch% tensor.value[index.value],
    by simpa [Core.Pure, Phrase.admitted, tensor.pure] using index.pure⟩

theorem read_eval {shape : Shape} (tensor : Term context (.tensor shape ty))
    (index : Term context (.index shape)) (input : Env base context) :
    (read tensor index).eval input = tensor.eval input (index.eval input) := by
  simp only [Term.eval, read, phrase_eval]

def literal (form : LiteralForm .top ty) (value : form.Carrier) : Term context ty :=
  ⟨.literal form value, rfl⟩

theorem literal_eval (form : LiteralForm .top ty) (value : form.Carrier)
    (input : Env base context) :
    (literal (context := context) form value).eval input = form.denote base value := by
  simp only [Term.eval, literal, phrase_eval]

def same {shape : Shape} (left right : Term context (.index shape)) : Term context .bool :=
  ⟨ch% left.value == right.value,
    by simpa [Core.Pure, Phrase.admitted, left.pure] using right.pure⟩

theorem same_eval {shape : Shape} (left right : Term context (.index shape))
    (input : Env base context) :
    (same left right).eval input = Shape.indexEqual shape (left.eval input) (right.eval input) := by
  simp only [Term.eval, same, phrase_eval]

def position (count : Nat) (positive : 0 < count) (place : Nat) : Term context (.index [count]) :=
  literal (.index [count]) (⟨place % count, Nat.mod_lt _ positive⟩, ())

theorem position_eval (count : Nat) (positive : 0 < count) (place : Nat)
    (input : Env base context) :
    (position (context := context) count positive place).eval input =
      ((⟨place % count, Nat.mod_lt _ positive⟩, ()) : Shape.Index [count]) := by
  simp only [Term.eval, position, literal, phrase_eval]
  rfl

def positions (shape : Shape) : Term context (.list (.index shape)) :=
  ⟨ch% range shape, rfl⟩

theorem positions_eval (shape : Shape) (input : Env base context) :
    Surface.Derived.ListLaw.denoteDecode base (.index shape)
      ((positions (context := context) shape).eval input) = Shape.enumerate shape := by
  simp only [Term.eval, positions, phrase_eval]
  exact Surface.Derived.ListLaw.denoteDecode_encode base (.index shape) _

end Term


/-! ### The weights a count reads -/

/-- The circuit's input weights as nonnegative reals, as the weight values evaluate. -/
noncomputable def weights (compiled : Compile.Compiled outer) (environment : Env base outer) :
    Weights NNReal :=
  fun key =>
    match compiled.inputs[key]? with
    | some input => ((inputTerms input).1.eval environment, (inputTerms input).2.eval environment)
    | none => (NNReal.one, NNReal.zero)

theorem weights_finite (compiled : Compile.Compiled outer) (environment : Env base outer)
    (key : Nat) :
    (ENNReal.finite (weights compiled environment key).1,
      ENNReal.finite (weights compiled environment key).2) = compiled.weights environment key := by
  unfold weights Compile.Compiled.weights
  cases compiled.inputs[key]? with
  | none => rfl
  | some input => exact inputTerms_eval input environment


/-- The indicator payoff, as nonnegative reals. -/
noncomputable def indicator (value : Bool) : NNReal :=
  cond value NNReal.one NNReal.zero


/-- A count in the nonnegative reals is the extended count of its embedded weights. -/
theorem orderedSum_finite (given : Weights NNReal) (order : List Nat) (assignment : Nat → Bool)
    (payoff : (Nat → Bool) → NNReal) :
    ENNReal.finite (orderedSum NNReal.semiring given order assignment payoff) =
      orderedSum ENNReal.semiring
        (fun key => (ENNReal.finite (given key).1, ENNReal.finite (given key).2)) order assignment
        (fun input => ENNReal.finite (payoff input)) := by
  induction order generalizing assignment with
  | nil => rfl
  | cons key rest induction =>
      change ENNReal.finite (NNReal.add (NNReal.mul _ _) (NNReal.mul _ _)) =
        ENNReal.add (ENNReal.mul _ _) (ENNReal.mul _ _)
      rw [← induction, ← induction]
      rfl

variable {context : Ctx} {grade : Grade} {ty : Ty} {source : Code context grade ty}
  {fragment : Fragment source}

/-- The nonnegative count at an accepting root is the table's weight. -/
@[trust_claim] theorem count_weight (table : Table.CheckedTable fragment)
    (input : Env base context) (pattern : List Bool) :
    ENNReal.finite (table.compilation.diagram.countAt NNReal.semiring table.compilation.order
        (weights fragment.compile input) indicator
        (table.compilation.rootAt (fragment.compile.accept pattern))) =
      table.weight input pattern := by
  have valid := checkCompilation_valid table.accepted
  have permutation := List.isPerm_iff.mp valid.2.1
  have nodup := permutation.nodup_iff.mpr List.nodup_range
  have bound := table.compilation.rootAt_bound valid _ (fragment.accept_bound pattern)
  rw [Table.CheckedTable.weight,
    weighted_count_sound NNReal.semiring _ _ valid.2.2.1 nodup _ _ _ bound (fun _ => false),
    weighted_count_sound ENNReal.semiring _ _ valid.2.2.1 nodup _ _ _ bound (fun _ => false),
    orderedSum_finite]
  have given : (fun key => (ENNReal.finite (weights fragment.compile input key).1,
        ENNReal.finite (weights fragment.compile input key).2)) =
      fragment.compile.weights input := funext (weights_finite fragment.compile input)
  rw [given]
  apply orderedSum_congr
  intro assignment
  cases table.compilation.diagram.eval assignment
      (table.compilation.rootAt (fragment.compile.accept pattern)) <;> rfl

/-! ### Outcomes -/

/-! ### The term at an index -/

section Chain

open Term (same position same_eval position_eval)

/-- The term at an index's position in a list, where the list holds one: one
test for each term it holds. -/
def chain {context : Ctx} {ty : Ty} {count : Nat} (positive : 0 < count)
    (index : Term context (.index [count])) :
    Nat → List (Option (Term context ty)) → Term context ty → Term context ty
  | _, [], fallback => fallback
  | start, none :: rest, fallback => chain positive index (start + 1) rest fallback
  | start, some term :: rest, fallback =>
      .choose
        (same index (position count positive start))
        term (chain positive index (start + 1) rest fallback)

/-- A chain that starts past the index holds no term for it. -/
theorem chain_miss {context : Ctx} {ty : Ty} {count : Nat} (positive : 0 < count)
    (index : Term context (.index [count])) (input : Env base context) :
    (terms : List (Option (Term context ty))) → (start : Nat) → (fallback : Term context ty) →
      start + terms.length ≤ count → (index.eval input).1.val < start →
      (chain positive index start terms fallback).eval input = fallback.eval input
  | [], _, _, _, _ => rfl
  | none :: rest, start, fallback, fits, before => by
      rw [List.length_cons] at fits
      exact chain_miss positive index input rest (start + 1) fallback (by omega) (by omega)
  | some term :: rest, start, fallback, fits, before => by
      rw [List.length_cons] at fits
      have inside : start < count := by omega
      have different : Shape.indexEqual [count] (index.eval input)
          ((⟨start % count, Nat.mod_lt _ positive⟩, ()) : Shape.Index [count]) = false := by
        cases held : Shape.indexEqual [count] (index.eval input)
            ((⟨start % count, Nat.mod_lt _ positive⟩, ()) : Shape.Index [count]) with
        | false => rfl
        | true =>
            have equal := congrArg (fun point : Shape.Index [count] => point.1.val)
              (Shape.indexEqual_iff.mp held)
            simp only [Nat.mod_eq_of_lt inside] at equal
            omega
      rw [chain, Term.choose_eval, same_eval, position_eval, different]
      exact chain_miss positive index input rest (start + 1) fallback (by omega) (by omega)

theorem chain_eval {context : Ctx} {ty : Ty} {count : Nat} (positive : 0 < count)
    (index : Term context (.index [count])) (input : Env base context) :
    (terms : List (Option (Term context ty))) → (start : Nat) → (fallback : Term context ty) →
      start + terms.length ≤ count → (position : Nat) →
      (index.eval input).1.val = start + position →
      (chain positive index start terms fallback).eval input =
        ((terms[position]?).join.getD fallback).eval input
  | [], _, _, _, _, _ => rfl
  | none :: rest, start, fallback, fits, position, placed => by
      rw [List.length_cons] at fits
      rw [chain]
      cases position with
      | zero =>
          exact chain_miss positive index input rest (start + 1) fallback (by omega) (by omega)
      | succ position =>
          exact chain_eval positive index input rest (start + 1) fallback (by omega) position
            (by omega)
  | some term :: rest, start, fallback, fits, position, placed => by
      have inside : start < count := by
        rw [List.length_cons] at fits
        omega
      rw [chain, Term.choose_eval, same_eval, position_eval]
      cases position with
      | zero =>
          have equal : Shape.indexEqual [count] (index.eval input)
              ((⟨start % count, Nat.mod_lt _ positive⟩, ()) : Shape.Index [count]) = true :=
            Shape.indexEqual_iff.mpr
              (Prod.ext (Fin.ext (by simpa [Nat.mod_eq_of_lt inside] using placed)) rfl)
          rw [equal]
          rfl
      | succ position =>
          have different : Shape.indexEqual [count] (index.eval input)
              ((⟨start % count, Nat.mod_lt _ positive⟩, ()) : Shape.Index [count]) = false := by
            cases held : Shape.indexEqual [count] (index.eval input)
                ((⟨start % count, Nat.mod_lt _ positive⟩, ()) : Shape.Index [count]) with
            | false => rfl
            | true =>
                have equal := congrArg (fun point : Shape.Index [count] => point.1.val)
                  (Shape.indexEqual_iff.mp held)
                simp only [Nat.mod_eq_of_lt inside] at equal
                omega
          rw [different]
          rw [List.length_cons] at fits
          exact chain_eval positive index input rest (start + 1) fallback (by omega) position
            (by omega)

end Chain

/-! ### Every outcome's count -/

/-- The finite universe a tuple of Booleans and indices ranges over. -/
def space : {ty : Ty} → Fragment.Shape ty → Exact.Enumerate.Universe ty
  | _, .unit => .unit
  | _, .bool => .bool
  | _, .index count lanes => .index count (nonzero := lanes)
  | _, .product left right => .product (space left) (space right)

/-- The literal form of a dense table over a shape's outcomes, whose entries
have the form `inner`. A tensor's entries are read at the entry place, and a
shape with no tensor is `inner` at the table's own place. -/
def literalForm :
    {ty : Ty} → (shape : Fragment.Shape ty) → {entry : Ty} →
      ((place : LiteralPlace) → LiteralForm place entry) →
      (place : LiteralPlace) → LiteralForm place ((space shape).Dense entry)
  | _, .unit, _, inner, place => inner place
  | _, .bool, _, inner, _ => .tensor [2] (inner .entry)
  | _, .index count _, _, inner, _ => .tensor [count] (inner .entry)
  | _, .product left right, _, inner, place => literalForm left (literalForm right inner) place

/-- The dense literal whose entry at an outcome is `leaf` at the outcome's
Booleans. -/
def literalValue :
    {ty : Ty} → (shape : Fragment.Shape ty) → {entry : Ty} →
      (inner : (place : LiteralPlace) → LiteralForm place entry) →
      ((place : LiteralPlace) → List Bool → (inner place).Carrier) →
      (place : LiteralPlace) → (literalForm shape inner place).Carrier
  | _, .unit, _, _, leaf, place => leaf place []
  | _, .bool, _, _, leaf, _ => fun cell => leaf .entry [decide (cell.val = 1)]
  | _, .index count _, _, _, leaf, _ => fun lane =>
      leaf .entry (Fragment.digits (Fragment.bitWidth count) lane.val)
  | _, .product left right, _, inner, leaf, place =>
      literalValue left (literalForm right inner)
        (fun place head =>
          literalValue right inner (fun place tail => leaf place (head ++ tail)) place)
        place

/-- A dense literal means the same table at either place when its entries do. -/
theorem literalValue_place :
    {ty : Ty} → (shape : Fragment.Shape ty) → {entry : Ty} →
      (inner : (place : LiteralPlace) → LiteralForm place entry) →
      (leaf : (place : LiteralPlace) → List Bool → (inner place).Carrier) →
      (∀ first second pattern,
        (inner first).denote base (leaf first pattern) =
          (inner second).denote base (leaf second pattern)) →
      (first second : LiteralPlace) →
      (literalForm shape inner first).denote base (literalValue shape inner leaf first) =
        (literalForm shape inner second).denote base (literalValue shape inner leaf second)
  | _, .unit, _, _, _, same, first, second => same first second []
  | _, .bool, _, _, _, _, _, _ => rfl
  | _, .index _ _, _, _, _, _, _, _ => rfl
  | _, .product left right, _, inner, _, same, first, second =>
      literalValue_place left (literalForm right inner) _
        (fun first second head =>
          literalValue_place right inner _ (fun first second tail => same first second (head ++ tail))
            first second)
        first second

/-- A dense literal's entry at an outcome is `leaf` at the outcome's Booleans. -/
theorem literalValue_read :
    {ty : Ty} → (shape : Fragment.Shape ty) → {entry : Ty} →
      (inner : (place : LiteralPlace) → LiteralForm place entry) →
      (leaf : (place : LiteralPlace) → List Bool → (inner place).Carrier) →
      (∀ first second pattern,
        (inner first).denote base (leaf first pattern) =
          (inner second).denote base (leaf second pattern)) →
      (place : LiteralPlace) → (point : ty.denote base) →
      (space shape).read base
          ((literalForm shape inner place).denote base (literalValue shape inner leaf place)) point =
        (inner place).denote base (leaf place (shape.bits point))
  | _, .unit, _, _, _, _, _, _ => rfl
  | _, .bool, _, _, _, same, place, point => by
      cases point <;> exact same .entry place _
  | _, .index _ _, _, _, _, same, place, _ => same .entry place _
  | _, .product left right, _, inner, leaf, same, place, point =>
      (congrArg (fun table => (space right).read base table point.2)
        (literalValue_read left (literalForm right inner)
          (fun place head =>
            literalValue right inner (fun place tail => leaf place (head ++ tail)) place)
          (fun first second head =>
            literalValue_place right inner _
              (fun first second tail => same first second (head ++ tail)) first second)
          place point.1)).trans
        (literalValue_read right inner _
          (fun first second tail => same first second (left.bits point.1 ++ tail)) place point.2)

/-- The value `leaf` gives at the Booleans of `point`: one test per Boolean,
and one per lane of an index, whose Booleans are the lane's digits. -/
def select {context : Ctx} :
    {ty : Ty} → Fragment.Shape ty → Term context ty → (List Bool → Term context Weight) →
      Term context Weight
  | _, .unit, _, leaf => leaf []
  | _, .bool, point, leaf => .choose point (leaf [true]) (leaf [false])
  | _, .index count lanes, point, leaf =>
      chain (Nat.pos_of_ne_zero lanes.out) point 0
        ((List.range count).map fun lane =>
          some (leaf (Fragment.digits (Fragment.bitWidth count) lane)))
        (leaf (Fragment.digits (Fragment.bitWidth count) 0))
  | _, .product left right, point, leaf =>
      select left (point.first (space left).ty_total (space right).ty_total) fun head =>
        select right (point.second (space left).ty_total (space right).ty_total) fun tail =>
          leaf (head ++ tail)

theorem select_eval {context : Ctx} :
    {ty : Ty} → (shape : Fragment.Shape ty) → (point : Term context ty) →
      (leaf : List Bool → Term context Weight) → (input : Env base context) →
      (select shape point leaf).eval input = (leaf (shape.bits (point.eval input))).eval input
  | _, .unit, _, _, _ => rfl
  | _, .bool, point, leaf, input => by
      rw [select, Term.choose_eval]
      cases point.eval input <;> rfl
  | _, .index count lanes, point, leaf, input => by
      rw [select, chain_eval _ point input _ 0 _ (by simp) (point.eval input).1.val (by simp),
        List.getElem?_map, List.getElem?_range (point.eval input).1.isLt]
      rfl
  | _, .product left right, point, leaf, input => by
      rw [select, select_eval left, select_eval right, Term.first_eval, Term.second_eval]
      rfl

/-- The outcome a table is being built at, bound at the head. -/
def point {ty : Ty} (shape : Fragment.Shape ty) (context : Ctx) : Term (ty :: context) ty :=
  ⟨ch% point ⊢ point, by simp [Core.Pure, Phrase.admitted, (space shape).ty_total]⟩

/-- Every list of Booleans of one length. -/
def patterns : Nat → List (List Bool)
  | 0 => [[]]
  | width + 1 => (patterns width).flatMap fun rest => [false :: rest, true :: rest]

theorem mem_patterns : (width : Nat) → (pattern : List Bool) → pattern.length = width →
    pattern ∈ patterns width
  | 0, [], _ => List.mem_singleton.mpr rfl
  | width + 1, head :: rest, length => by
      rw [patterns, List.mem_flatMap]
      refine ⟨rest, mem_patterns width rest (Nat.succ.inj length), ?_⟩
      cases head <;> simp

end RePPL.Inference.Circuits.Discrete.Value

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
