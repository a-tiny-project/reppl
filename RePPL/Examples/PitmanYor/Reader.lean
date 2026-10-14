import RePPL.Examples.PitmanYor
import RePPL.Ch.Finite.View
import Trust.Claim

/-! # The seat draw, read by the finite evaluator

At every seating the finite evaluator reads each lane's weight as the literal of
its clamped `share` and the checker accepts the weights, so the categorical draw
has a rational table: `seatDraw_reads`. No seating is assumed valid.
-/

set_option autoImplicit false

namespace RePPL.Examples.PitmanYor

open RePPL.Ch RePPL.Ch.Finite
open Problib.Probability
open Problib.Linear.Rational (listSum)

variable (n : Nat)

/-! ### The weights at exact terms -/

private theorem realLt_rat (left right : Rat) :
    base.realLt (base.realLiteral left) (base.realLiteral right) = decide (left < right) := rfl

private theorem sumFold {ι : Type} (indices : List ι) (term : ι → Rat) :
    indices.foldr (fun index total => base.realAdd (base.realLiteral (term index)) total)
        (base.realLiteral 0) = base.realLiteral (listSum indices term) := by
  induction indices with
  | nil => rfl
  | cons index rest previous => rw [List.foldr_cons, previous] <;> rfl

private theorem lanePositions_read {context : Ctx}
    (pure : Pure (lanePositions n (context := context))) (environment : Env base context)
    (lane : Lane n) :
    (lanePositions n).eval base pure environment lane = base.realLiteral (lane.1.val : Rat) := rfl

private theorem countFold (seating : List Nat) (label : Nat) :
    seating.foldr (fun item value =>
        bif Nat.beq item label then base.realAdd value (base.realLiteral 1) else value)
      (base.realLiteral 0) = base.realLiteral (seating.count label : Rat) := by
  induction seating with
  | nil => rfl
  | cons item rest previous =>
      rw [List.foldr_cons, previous, List.count_cons]
      by_cases same : item = label
      · subst same
        rw [Nat.beq_refl, ite_eq_left (beq_self_eq_true item),
          show ((rest.count item + 1 : Nat) : Rat) = (rest.count item : Rat) + 1 by push_cast; rfl]
        rfl
      · have differs : Nat.beq item label = false := by
          cases equal : Nat.beq item label
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true equal) same
        rw [differs, ite_eq_right (fun equal => same ((Nat.beq_eq_true_eq item label) ▸ equal))]
        rfl

/-- A lane's count, read through the code's fold. -/
@[trust_claim] theorem laneCounts_read (seating : List Nat) (lane : Lane n) :
    (laneCounts n).eval base rfl (seating, ()) lane = base.realLiteral (count n seating lane) := by
  refine Eq.trans ?_ (countFold seating lane.1.val)
  simp only [laneCounts, Phrase.eval, Var.get]
  congr 1
  funext item value
  try simp only [Phrase.eval, Var.get]
  split
  next same => rw [show Nat.beq item lane.1.val = true from same]; rfl
  next differs => rw [show Nat.beq item lane.1.val = false from differs]; rfl

/-- The occupied-lane count, read through the code's sum. -/
@[trust_claim] theorem tableCount_read (seating : List Nat) :
    (tableCount n).eval base rfl
        (fun lane => base.realLiteral (count n seating lane), seating, ()) =
      base.realLiteral (occupied n seating) := by
  refine Eq.trans ?_ (sumFold (lanes n) fun lane => if 0 < count n seating lane then 1 else 0)
  change List.foldr _ _ (lanes n) = _
  congr 1
  funext lane total
  simp only [Phrase.eval, Var.get, realLt_rat]
  by_cases positive : 0 < count n seating lane <;>
    simp only [positive, decide_true, decide_false, ↓reduceIte] <;> rfl

/-- The denominator, read through the code's fold. -/
@[trust_claim] theorem denominator_read (tables : base.real) (counts : Lane n → base.real)
    (seating : List Nat) :
    (denominator n).eval base rfl (tables, counts, seating, ()) =
      base.realLiteral ((seating.length : Rat) + 1) := by
  show seating.foldr (fun _ value => base.realAdd value (base.realLiteral 1))
    (base.realLiteral 1) = _
  induction seating with
  | nil =>
      show Term.rat 1 = Term.rat (((0 : Nat) : Rat) + 1)
      simp [Rat.zero_add]
  | cons label rest previous =>
      rw [List.foldr_cons, previous]
      show Term.rat ((rest.length : Rat) + 1 + 1) = _
      rw [List.length_cons]
      push_cast
      try rfl

/-- A lane's weight: its share, clamped at zero. -/
def weight (seating : List Nat) (lane : Lane n) : NNRat :=
  if nonnegative : 0 ≤ share n seating lane then ⟨share n seating lane, nonnegative⟩ else 0

private theorem clamp_rat (value : Rat) :
    base.toNNReal (base.realLiteral value) =
      NNTerm.ofNNRat (if nonnegative : 0 ≤ value then ⟨value, nonnegative⟩ else 0) := by
  apply Subtype.ext
  show (if 0 ≤ value then Term.rat value else Term.rat 0) = _
  by_cases nonnegative : 0 ≤ value
  · rw [ite_eq_left nonnegative, dite_eq_left nonnegative] <;> rfl
  · rw [ite_eq_right nonnegative, dite_eq_right nonnegative] <;> rfl

/-- The weights are the clamped rational shares as literals, at every list. -/
@[trust_claim] theorem seatWeights_read (seating : List Nat) :
    (seatWeights n).eval base (seatWeights_pure n) (seating, ()) =
      fun lane => NNTerm.ofNNRat (weight n seating lane) := by
  funext lane
  have counts : (laneCounts n).eval base rfl (seating, ()) =
      fun lane => base.realLiteral (count n seating lane) := funext (laneCounts_read n seating)
  refine Eq.trans ?_ (clamp_rat (share n seating lane))
  simp only [seatWeights, Phrase.eval]
  rw [counts, tableCount_read, denominator_read]
  simp only [laneWeights, Phrase.eval, Var.get, lanePositions_read, realLt_rat]
  unfold share
  by_cases first : 0 < count n seating lane
  · simp only [first, decide_true, ↓reduceIte] <;> rfl
  by_cases second : (lane.1.val : Rat) < occupied n seating
  · simp only [first, second, decide_true, decide_false, ↓reduceIte] <;> rfl
  by_cases third : occupied n seating < (lane.1.val : Rat)
  · simp only [first, second, third, decide_true, decide_false, ↓reduceIte] <;> rfl
  simp only [first, second, third, decide_false, ↓reduceIte] <;> rfl

/-! ### The checker accepts the weights -/

section Rules

variable {context : Ctx} {environment : Env base context} {certs : EnvCert context}

private theorem tabulate_checks {shape : Shape} {element : Ty}
    {body : Val (.index shape :: context) element} {pure : Pure (Phrase.tabulate body)}
    (rows : ∀ index, (check body pure (index, environment) ((), certs)).isSome = true) :
    (check (.tabulate body) pure environment certs).isSome = true := by
  simp only [check]
  split
  · rfl
  · exact absurd (List.all_eq_true.mpr fun index _ => rows index) ‹_›

private theorem ite_checks {result : Ty} {condition : Val context .bool}
    {left right : Val context result} {pure : Pure (Phrase.ite condition left right)}
    (conditionChecks : (check condition (Pure.left pure) environment certs).isSome = true)
    (leftChecks : (check left (Pure.left (Pure.right pure)) environment certs).isSome = true)
    (rightChecks : (check right (Pure.right (Pure.right pure)) environment certs).isSome = true) :
    (check (.ite condition left right) pure environment certs).isSome = true := by
  obtain ⟨cert, found⟩ := Option.isSome_iff_exists.mp conditionChecks
  simp only [check, found, Option.bind_eq_bind, Option.bind_some]
  generalize condition.eval base (Pure.left pure) environment = value
  cases value
  · exact rightChecks
  · exact leftChecks

private theorem unary_checks {argument result : Ty} {op : UnaryOp argument result}
    {child : Val context argument} {pure : Pure (Phrase.unary op child)}
    (plain : op.compares = false)
    (childChecks : (check child pure environment certs).isSome = true) :
    (check (.unary op child) pure environment certs).isSome = true := by
  obtain ⟨cert, found⟩ := Option.isSome_iff_exists.mp childChecks
  simp only [check, found, Option.bind_eq_bind, Option.bind_some,
    UnaryOp.decided_of_compares op plain, ite_true] <;> rfl

private theorem sum_checks {shape : Shape} {tensor : Val context (.tensor shape .real)}
    {pure : Pure (Phrase.reduce .sum .real tensor)}
    (tensorChecks : (check tensor pure environment certs).isSome = true) :
    (check (.reduce .sum .real tensor) pure environment certs).isSome = true := by
  obtain ⟨cert, found⟩ := Option.isSome_iff_exists.mp tensorChecks
  simp only [check, found, Option.bind_eq_bind, Option.bind_some] <;> rfl

private theorem bound_checks {argument result : Ty} {body : Val (argument :: context) result}
    {bound : Val context argument} {pure : Pure (Phrase.app (.lam body) bound)}
    {boundCert : Cert argument}
    (boundFound : check bound (Pure.right pure) environment certs = some boundCert)
    (bodyChecks : (check body (Pure.right (Pure.right (Pure.left pure)))
      (bound.eval base (Pure.right pure) environment, environment)
      (boundCert, certs)).isSome = true) :
    (check (.app (.lam body) bound) pure environment certs).isSome = true := by
  simp only [check, boundFound, Option.bind_eq_bind, Option.bind_some] <;> exact bodyChecks

theorem fold_checks {element result : Ty} {body : Val (result :: element :: context) result}
    {initial : Val context result} {values : Val context (.list element)}
    {pure : Pure (Phrase.listFold (.lam (.lam body)) initial values)}
    (initialChecks : (check initial (Pure.left (Pure.right pure)) environment certs).isSome = true)
    (valuesChecks : (check values (Pure.right (Pure.right pure)) environment certs).isSome = true)
    (bodyChecks : ∀ accumulator item accumulatorCert itemCert,
      (check body (Pure.right (Pure.right (Pure.right (Pure.right (Pure.left pure)))))
        (accumulator, item, environment) (accumulatorCert, itemCert, certs)).isSome = true) :
    (check (.listFold (.lam (.lam body)) initial values) pure environment certs).isSome = true := by
  obtain ⟨initialCert, initialFound⟩ := Option.isSome_iff_exists.mp initialChecks
  obtain ⟨valuesCert, valuesFound⟩ := Option.isSome_iff_exists.mp valuesChecks
  obtain ⟨cert, found⟩ := foldCert_of_steps
    ((Phrase.lam (.lam body)).eval base (Pure.left pure) environment)
    (fun item itemCert => some fun accumulator accumulatorCert =>
      check body (Pure.right (Pure.right (Pure.right (Pure.right (Pure.left pure)))))
        (accumulator, item, environment) (accumulatorCert, itemCert, certs))
    (initial.eval base (Pure.left (Pure.right pure)) environment) initialCert valuesCert.1
    (values.eval base (Pure.right (Pure.right pure)) environment) valuesCert.2
    fun item _ itemCert accumulator accumulatorCert =>
      ⟨_, rfl, bodyChecks accumulator item accumulatorCert itemCert⟩
  simp only [check, initialFound, valuesFound, Option.bind_eq_bind, Option.bind_some]
  exact (congrArg (fun folded => (folded.bind fun pair => some pair.2).isSome) found).trans rfl

end Rules

private theorem laneCounts_checks (seating : List Nat) (certs : EnvCert [.list .nat]) :
    (check (laneCounts n) rfl (seating, ()) certs).isSome = true :=
  tabulate_checks fun _ => fold_checks rfl rfl fun _ _ _ _ => ite_checks rfl rfl rfl

private theorem tableCount_checks (counts : Lane n → Rat) (seating : List Nat)
    (certs : EnvCert [.tensor [n + 1] .real, .list .nat]) :
    (check (tableCount n) rfl
      (fun lane => base.realLiteral (counts lane), seating, ()) certs).isSome = true :=
  sum_checks (tabulate_checks fun _ => ite_checks rfl rfl rfl)

private theorem denominator_checks
    (environment : Env base [.real, .tensor [n + 1] .real, .list .nat])
    (certs : EnvCert [.real, .tensor [n + 1] .real, .list .nat]) :
    (check (denominator n) rfl environment certs).isSome = true :=
  fold_checks rfl rfl fun _ _ _ _ => rfl

private theorem laneWeights_checks (total tables : Rat) (counts : Lane n → Rat)
    (seating : List Nat) (certs : EnvCert [.real, .real, .tensor [n + 1] .real, .list .nat]) :
    (check (laneWeights n) rfl (base.realLiteral total, base.realLiteral tables,
      fun lane => base.realLiteral (counts lane), seating, ()) certs).isSome = true :=
  tabulate_checks fun _ => unary_checks rfl
    (ite_checks rfl rfl (ite_checks rfl rfl (ite_checks rfl rfl rfl)))

/-- The checker accepts the weights at every seating. -/
@[trust_claim] theorem seatWeights_accepted (seating : List Nat) :
    accepts (seatWeights n) (seatWeights_pure n) (seating, ()) = true := by
  have counts : (laneCounts n).eval base rfl (seating, ()) =
      fun lane => base.realLiteral (count n seating lane) := funext (laneCounts_read n seating)
  obtain ⟨countsCert, countsFound⟩ := Option.isSome_iff_exists.mp
    (laneCounts_checks n seating (EnvCert.trusted _))
  obtain ⟨tablesCert, tablesFound⟩ := Option.isSome_iff_exists.mp
    (tableCount_checks n (count n seating) seating (countsCert, EnvCert.trusted _))
  obtain ⟨totalCert, totalFound⟩ := Option.isSome_iff_exists.mp (denominator_checks n
    (base.realLiteral (occupied n seating), fun lane => base.realLiteral (count n seating lane),
      seating, ()) (tablesCert, countsCert, EnvCert.trusted _))
  have checks : (check (seatWeights n) (seatWeights_pure n) (seating, ())
      (EnvCert.trusted _)).isSome = true := by
    refine bound_checks countsFound ?_
    rw [counts]
    refine bound_checks tablesFound ?_
    rw [tableCount_read]
    refine bound_checks totalFound ?_
    rw [denominator_read]
    exact laneWeights_checks n _ _ (count n seating) seating _
  obtain ⟨cert, found⟩ := Option.isSome_iff_exists.mp checks
  exact accepts_of_full found rfl

/-! ### The draw's rational table -/

/-- Every lane at a weight, in enumeration order. -/
def laneTable (weights : Lane n → NNRat) : FiniteMeasure (Lane n) :=
  ⟨(lanes n).map fun lane => (lane, weights lane)⟩

/-- The seat draw's table: each lane at its weight over the total, zero-weight
lanes included, and every lane at the reciprocal count when the total is zero. -/
def laneShares (seating : List Nat) : FiniteMeasure (Lane n) :=
  if nonzero : (laneTable n (weight n seating)).total ≠ 0 then
    (laneTable n (weight n seating)).scale (NNRat.inverse _ nonzero)
  else laneTable n fun _ => Shape.reciprocalCount [n + 1]

private theorem laneRows_rational (weights : Lane n → NNRat) :
    laneRows (n + 1) (fun lane => NNTerm.ofNNRat (weights lane)) =
      Table.ofFinite (laneTable n weights) :=
  congrArg Table.mk (List.map_map
    (g := fun entry : Lane n × NNRat => (entry.1, NNTerm.ofNNRat entry.2))
    (f := fun lane => (lane, weights lane)) (l := lanes n)).symm

/-- The evaluator's table of `Code.categorical` at the seat weights is
`laneShares`, at every seating. -/
@[trust_claim] theorem seatDraw_reads (seating : List Nat) :
    RationalOut (Code.categorical (seatWeights n)) (seating, ()) (laneShares n seating) := by
  show table? (Code.categorical (seatWeights n)) (seating, ()) = some _
  rw [table?_categorical (seatWeights n) (seatWeights_pure n) (seating, ())
    (seatWeights_accepted n seating), seatWeights_read, categoricalTable?,
    laneRows_rational n (weight n seating), Table.total_ofFinite]
  unfold laneShares
  by_cases nonzero : (laneTable n (weight n seating)).total ≠ 0
  · rw [NNTerm.positive?_ofNNRat nonzero, dite_eq_left nonzero]
    exact congrArg some (Table.divide_ofFinite _ nonzero)
  · have refused : (NNTerm.ofNNRat 0).positive? = some false := by
      show some (decide ((0 : Rat) < 0)) = some false
      rw [decide_eq_false Rat.lt_irrefl]
    rw [dite_eq_right nonzero, Decidable.not_not.mp nonzero, refused]
    exact congrArg some (laneRows_rational n _)

end RePPL.Examples.PitmanYor
