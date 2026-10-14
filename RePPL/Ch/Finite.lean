import RePPL.Ch.Finite.Threshold
import RePPL.Ch.Finite.Rename
import RePPL.Ch.Finite.Table
import Trust.Claim

/-! # The finite evaluator's numbers

The finite evaluator computes a finite program's law as a table. Its numbers
are exact real terms (`Finite.Term`): rational literals closed under addition,
subtraction, multiplication, division, negation, `exp`, `log`, `sqrt` and `π`.
Each term denotes the real it names, so `base` reads every real of a program
exactly, and a table's weights are nonnegative terms (`Finite.Table`).

Order on the reals is not decidable, so `base.realLt` answers the comparison
`Term.lt?` decides and `false` where it decides nothing. That answer is never
read as a fact: the checker (`Finite.Check`) accepts a value only when every
comparison its evaluation makes was decided, and `table?` reads no value the
checker refuses.

Two pieces read no number, and every evaluator shares them: the partial
renaming that drops an unread binder (`Finite.Rename`) and the table of a flip
at a literal threshold (`Finite.Threshold`). The evaluator that reads every
real as a rational is `Rational`.
-/

set_option autoImplicit false

namespace RePPL.Ch

namespace Finite

/-- Exact real carriers for the finite Church fragment. Every operation is the
term's smart constructor, so a computation that meets only rationals computes
the rational literal `Rat` arithmetic gives. A comparison answers what
`Term.lt?` decides, and `false` where it decides nothing. -/
@[implicit_reducible] def base : Base where
  real := Term
  nnreal := NNTerm
  positive := PosTerm
  unitInterval := UnitTerm
  realLiteral := Term.rat
  nnrealLiteral := NNTerm.ofNNRat
  positiveLiteral := fun value => PosTerm.ofRat value.val value.property
  intervalLiteral := fun value =>
    UnitTerm.ofRat value.value.val value.value.nonnegative value.at_most_one
  intervalLt := fun left right => (Term.lt? left.val right.val).getD false
  realAdd := Term.sum
  realMul := Term.product
  realSub := Term.difference
  realDiv := Term.quotient
  natToReal := fun value => Term.rat (value : Rat)
  natFloor := fun value => value.natFloor?.getD 0
  intervalToReal := fun value => value.val
  toNNReal := NNTerm.clamp
  nnrealToReal := fun value => value.val
  positiveToReal := fun value => value.val
  positiveToNNReal := PosTerm.toNNTerm
  intervalToNNReal := UnitTerm.toNNTerm
  positiveAdd := PosTerm.add
  positiveAddNNReal := PosTerm.addNN
  positiveMul := PosTerm.mul
  positiveDiv := PosTerm.div
  realDivPositive := fun left right => Term.quotient left right.val
  positiveSqrt := PosTerm.sqrt
  expPositive := PosTerm.exp
  logPositive := fun value => Term.logarithm value.val
  lgamma := fun value => .symbol .lgamma value.val
  log1p := fun value => Term.logarithm (Term.sum (.rat 1) value)
  sin := .symbol .sin
  cos := .symbol .cos
  atan := .symbol .atan
  normalCdf := UnitTerm.normalCdf
  logNormalCdf := .symbol .logNormalCdf
  positivePi := PosTerm.pi
  toPositive := PosTerm.guard
  realNeg := Term.negation
  realLt := fun left right => (Term.lt? left right).getD false
  nnrealAdd := NNTerm.add
  nnrealMul := NNTerm.mul
  nnrealLt := fun left right => (Term.lt? left.val right.val).getD false

/-! ### Partial binds -/

private def bindRows? {α β : Type}
    (continuation : α → Option (Table β)) :
    List (α × NNTerm) → Option (List (β × NNTerm))
  | [] => some []
  | row :: rest => do
      let inner ← continuation row.1
      let tail ← bindRows? continuation rest
      pure ((inner.scale row.2).weights ++ tail)

/-- Demand-sensitive bind over an ordered table: the continuation runs at the
source's rows and nowhere else, and any row it refuses refuses the bind. -/
def bindTable? {α β : Type} (source : Table α) (continuation : α → Option (Table β)) :
    Option (Table β) := do
  let rows ← bindRows? continuation source.weights
  pure ⟨rows⟩

private theorem bindRows?_of_rows {α β : Type}
    (weights : List (α × NNTerm)) (kernel : α → Table β)
    (continuation : α → Option (Table β))
    (equal : ∀ row ∈ weights, continuation row.1 = some (kernel row.1)) :
    bindRows? continuation weights = some ((Table.bind ⟨weights⟩ kernel).weights) := by
  induction weights with
  | nil => rfl
  | cons row rest induction =>
      have restEqual : ∀ row ∈ rest, continuation row.1 = some (kernel row.1) :=
        fun row member => equal row (List.mem_cons_of_mem _ member)
      simp only [bindRows?, equal row (by simp), induction restEqual]
      rfl

/-- Bind needs continuation evidence only at the source rows it evaluates. -/
@[trust_claim] theorem bindTable?_of_rows {α β : Type} (source : Table α) (kernel : α → Table β)
    (continuation : α → Option (Table β))
    (equal : ∀ row ∈ source.weights, continuation row.1 = some (kernel row.1)) :
    bindTable? source continuation = some (Table.bind source kernel) := by
  cases source with
  | mk weights =>
      rw [bindTable?, bindRows?_of_rows weights kernel continuation equal]
      rfl

/-- A partial table of a total kernel is that kernel's bind. -/
@[trust_claim] theorem bindTable?_total {α β : Type} (source : Table α) (kernel : α → Table β) :
    bindTable? source (fun value => some (kernel value)) = some (Table.bind source kernel) :=
  bindTable?_of_rows source kernel _ fun _ _ => rfl

/-- A bind over no rows is the empty table, whatever the continuation is. -/
theorem bindTable?_nil {α β : Type} (continuation : α → Option (Table β)) :
    bindTable? ⟨[]⟩ continuation = some ⟨[]⟩ := rfl

/-- One row off the front of a bind. -/
theorem bindTable?_cons {α β : Type} (continuation : α → Option (Table β))
    (row : α × NNTerm) (rest : List (α × NNTerm)) :
    bindTable? ⟨row :: rest⟩ continuation
      = (continuation row.1).bind fun inner =>
          (bindTable? ⟨rest⟩ continuation).map fun tail =>
            ⟨(inner.scale row.2).weights ++ tail.weights⟩ := by
  simp only [bindTable?, bindRows?]
  cases continuation row.1 with
  | none => rfl
  | some inner =>
      cases bindRows? continuation rest with
      | none => rfl
      | some tail => rfl

/-- A defined bind ran its continuation at every row of its source, and is the
bind of the tables those rows gave. -/
@[trust_claim] theorem bindTable?_rows {α β : Type} (source : Table α)
    (continuation : α → Option (Table β)) {table : Table β}
    (defined : bindTable? source continuation = some table) :
    ∃ kernel : α → Table β,
      (∀ row ∈ source.weights, continuation row.1 = some (kernel row.1)) ∧
        table = source.bind kernel := by
  have rows : ∀ row ∈ source.weights, ∃ inner, continuation row.1 = some inner := by
    cases source with
    | mk weights =>
      induction weights generalizing table with
      | nil => intro row member; cases member
      | cons head tail induction =>
        rw [bindTable?_cons] at defined
        revert defined
        cases headFound : continuation head.1 with
        | none => intro defined; cases defined
        | some inner =>
          cases tailFound : bindTable? ⟨tail⟩ continuation with
          | none => intro defined; cases defined
          | some tailTable =>
            intro _ row member
            cases member with
            | head => exact ⟨inner, headFound⟩
            | tail _ member => exact induction tailFound row member
  have found : ∀ row ∈ source.weights,
      continuation row.1 = some ((continuation row.1).getD 0) := by
    intro row member
    obtain ⟨inner, equal⟩ := rows row member
    rw [equal]
    rfl
  refine ⟨fun value => (continuation value).getD 0, found, ?_⟩
  exact Option.some.inj (defined.symm.trans
    (bindTable?_of_rows source (fun value => (continuation value).getD 0) continuation found))

end Finite

end RePPL.Ch
