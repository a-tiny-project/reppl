import RePPL.Ag.Density
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! # Densities of exact tables

A density of a program's exact table against a reference table is checked one
support point at a time. Two values are decided to be the same real, or two
different reals, by a `FiniteEquality`: at `ℝ` two values are the same when
their terms are identical and different when their enclosures separate, and
otherwise the check refuses and names both. At each point of the program's
support, the program's and the reference's weights there are terms; the
density is their quotient where the reference's weight is decided positive,
and zero where both are decided zero. The delivered lambda tests for each
point with code that compares against the point's quotation.
-/

set_option autoImplicit false

namespace RePPL.Ag

open Ch Ch.Semantics Problib.Measure Problib.Probability Problib.Real
open Problib.Real.Construction

/-- Decide whether two values of a first-order type are the same real value,
and test for a value in Church code. A decision may refuse, with a line that
names both values. -/
structure FiniteEquality {result : Ty} (resultType : FirstOrder result) where
  total : result.total = true
  decide? : result.denote Finite.base → result.denote Finite.base → Option Bool
  decide?_sound : ∀ {left right answer}, decide? left right = some answer →
    (Finite.embed resultType left = Finite.embed resultType right ↔ answer = true)
  render : result.denote Finite.base → String
  refusal : result.denote Finite.base → result.denote Finite.base → String
  test? : result.denote Finite.base → Option ([result] ⊢ 𝔹)
  test?_pure : ∀ {value code}, test? value = some code → Ch.Pure code
  test?_iff : ∀ {value code}, test? value = some code →
    ∀ (pure : Ch.Pure code) input, code.eval Semantics.base pure (input, ()) = true ↔
      input = Finite.embed resultType value

/-- The test for a Boolean. -/
def boolTest : Bool → ([𝔹] ⊢ 𝔹)
  | true => .var .head
  | false => .ite (.var .head) (.bool false) (.bool true)

@[trust_claim] theorem boolTest_eval (value input : Bool) (pure : Ch.Pure (boolTest value)) :
    (boolTest value).eval Semantics.base pure (input, ()) = (input == value) := by
  cases value <;> cases input <;> rfl

/-- Booleans compare as themselves. -/
@[trust_claim] def FiniteEquality.bool : FiniteEquality FirstOrder.bool where
  total := rfl
  decide? left right := some ((show Bool from left) == right)
  decide?_sound {left right _} decided := by
    cases decided
    show (show Bool from left) = right ↔ ((show Bool from left) == right) = true
    exact beq_iff_eq.symm
  render value := toString (show Bool from value)
  refusal _ _ := ""
  test? value := some (boolTest value)
  test?_pure {value _} found := by cases found; cases value <;> rfl
  test?_iff {value _} found := by
    cases found
    intro pure input
    rw [boolTest_eval]
    exact beq_iff_eq

/-- Atoms compare as strings. -/
@[trust_claim] def FiniteEquality.atom : FiniteEquality FirstOrder.atom where
  total := rfl
  decide? left right := some (decide ((show String from left) = right))
  decide?_sound {left right _} decided := by
    cases decided
    show (show String from left) = right ↔ decide ((show String from left) = right) = true
    exact decide_eq_true_iff.symm
  render value := show String from value
  refusal _ _ := ""
  test? value := some (.atomEq (.var .head) (.atom value))
  test?_pure found := by cases found; rfl
  test?_iff {value _} found := by
    cases found
    intro _ input
    exact decide_eq_true_iff

/-- Two term values are the same real when their terms are identical, and
different reals when one's enclosure lies below the other's. -/
def realDecide? (left right : Finite.Term) : Option Bool :=
  if left = right then some true
  else if Finite.Term.lt? left right == some true || Finite.Term.lt? right left == some true then
    some false
  else none

@[trust_claim] theorem realDecide?_sound {left right : Finite.Term} {answer : Bool}
    (decided : realDecide? left right = some answer) :
    (left.denote = right.denote ↔ answer = true) := by
  unfold realDecide? at decided
  split at decided
  · rename_i same
    cases decided
    subst same
    exact iff_of_true rfl rfl
  · split at decided
    · rename_i _ separated
      cases decided
      refine iff_of_false (fun equal => ?_) Bool.false_ne_true
      simp only [Bool.or_eq_true, beq_iff_eq] at separated
      rcases separated with below | above
      · have less := (Finite.Term.lt?_sound _ _ _ below).mp rfl
        rw [equal] at less
        exact Dedekind.lt_irrefl _ less
      · have less := (Finite.Term.lt?_sound _ _ _ above).mp rfl
        rw [equal] at less
        exact Dedekind.lt_irrefl _ less
    · cases decided

/-- The test for a real `value`: neither below nor above it. -/
def realTest (value : [ℝ] ⊢ ℝ) : [ℝ] ⊢ 𝔹 :=
  .ite (.realLt (.var .head) value) (.bool false)
    (.ite (.realLt value (.var .head)) (.bool false) (.bool true))

@[trust_claim] theorem realTest_eval {value : [ℝ] ⊢ ℝ} (valuePure : Ch.Pure value)
    (pure : Ch.Pure (realTest value)) (input : Ty.real.denote Semantics.base) :
    (realTest value).eval Semantics.base pure (input, ()) = true ↔
      input = value.eval Semantics.base valuePure (input, ()) := by
  have lt : ∀ left right : Ty.real.denote Semantics.base,
      BinaryOp.eval Semantics.base BinaryOp.realLt left right =
        boolIndicator (fun point => Dedekind.lt point right) left := fun _ _ => rfl
  have head : Var.get Semantics.base (Var.head (context := [])) (input, ()) = input := rfl
  simp only [realTest, Phrase.eval, lt, head]
  generalize value.eval Semantics.base _ (input, ()) = point
  simp only [boolIndicator]
  rcases Dedekind.lt_trichotomy input point with less | equal | greater
  · simp only [less, decide_true]
    exact iff_of_false Bool.false_ne_true fun equal => by subst equal; exact Dedekind.lt_irrefl _ less
  · subst equal
    simp only [Dedekind.lt_irrefl, decide_false]
  · have notBelow : ¬Dedekind.lt input point := fun less => Dedekind.lt_irrefl _
      (Dedekind.lt_trans less greater)
    simp only [notBelow, greater, decide_false, decide_true]
    exact iff_of_false Bool.false_ne_true fun equal => by subst equal; exact Dedekind.lt_irrefl _ greater

/-- Reals compare by identical terms or separated enclosures. A pair that is
neither refuses: the precision of every enclosure is stated in the refusal. -/
@[trust_claim] def FiniteEquality.real : FiniteEquality FirstOrder.real where
  total := rfl
  decide? left right := realDecide? left right
  decide?_sound decided := realDecide?_sound decided
  render value := Finite.Term.render value
  refusal left right := s!"the term evaluator cannot decide whether {Finite.Term.render left} and {Finite.Term.render right} are the same real: the terms differ and their enclosures at precision 2^-{Finite.Term.precision} overlap"
  test? value := (Finite.quote? (context := [.real]) .real value).map realTest
  test?_pure {value _} found := by
    cases quoted : Finite.quote? (context := [.real]) .real value with
    | none => simp only [quoted, Option.map_none] at found; cases found
    | some code =>
        simp only [quoted, Option.map_some, Option.some.injEq] at found
        subst found
        obtain ⟨pure, _⟩ := Finite.quote?_denote .real value quoted
        exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, pure⟩,
          Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr
            ⟨Bool.and_eq_true_iff.mpr ⟨pure, rfl⟩, rfl⟩⟩⟩
  test?_iff {value _} found := by
    cases quoted : Finite.quote? (context := [.real]) .real value with
    | none => simp only [quoted, Option.map_none] at found; cases found
    | some code =>
        simp only [quoted, Option.map_some, Option.some.injEq] at found
        subst found
        obtain ⟨valuePure, denote⟩ := Finite.quote?_denote .real value quoted
        intro pure input
        rw [realTest_eval valuePure pure input]
        exact iff_of_eq (congrArg (input = ·) (denote (input, ())))

/-! ### Checking a density -/

/-- The pointwise law of a density entry. -/
abbrev EntryLaw {result : Ty} {resultType : FirstOrder result}
    (table reference : Finite.Table (result.denote Finite.base))
    (entry : DensityEntry resultType) : Prop :=
  Finite.embedTable resultType table (Set.singleton (Finite.embed resultType entry.point)) =
    ENNReal.mul
      (Finite.embedTable resultType reference
        (Set.singleton (Finite.embed resultType entry.point)))
      (ENNReal.finite entry.density.denote)

/-- A table's weight at a point, where every row is decided against it. -/
@[trust_claim] theorem weightAt {result : Ty} {resultType : FirstOrder result}
    (equality : FiniteEquality resultType) (table : Finite.Table (result.denote Finite.base))
    (point : result.denote Finite.base)
    (decided : (table.weights.all fun row => (equality.decide? row.1 point).isSome) = true) :
    Finite.embedTable resultType table (Set.singleton (Finite.embed resultType point)) =
      ENNReal.finite
        (table.weightWhere fun value => equality.decide? value point == some true).denote := by
  refine Finite.Table.toMeasure_map_weightWhere _ _ _ (resultType.singleton_measurable _) _
    fun row member => ?_
  obtain ⟨answer, found⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp decided row member)
  rw [found]
  refine (show Finite.embed resultType row.1 = Finite.embed resultType point ↔ _ from
    equality.decide?_sound found).trans ?_
  cases answer <;> decide

private theorem finite_zero : ENNReal.finite Finite.NNTerm.zero.denote = ENNReal.zero :=
  congrArg ENNReal.finite Finite.NNTerm.denote_zero

private theorem eq_zero_of_not_positive {value : Finite.NNTerm}
    (decided : value.positive? = some false) : value.denote = NNReal.zero :=
  Classical.byContradiction fun nonzero =>
    Bool.false_ne_true ((Finite.NNTerm.positive?_sound decided).mpr
      ((NNReal.zero_lt_iff_ne_zero _).mpr nonzero))

/-- The density at one support point, with its law. -/
@[trust_claim] def entry? {result : Ty} {resultType : FirstOrder result} (equality : FiniteEquality resultType)
    (table reference : Finite.Table (result.denote Finite.base))
    (point : result.denote Finite.base) :
    Except String { entry : DensityEntry resultType // EntryLaw table reference entry } :=
  match tableDecided : (table.weights.all fun row => (equality.decide? row.1 point).isSome),
      referenceDecided : (reference.weights.all fun row =>
        (equality.decide? row.1 point).isSome) with
  | false, _ => .error (match table.weights.find? fun row =>
        (equality.decide? row.1 point).isNone with
      | some row => equality.refusal row.1 point
      | none => equality.refusal point point)
  | true, false => .error (match reference.weights.find? fun row =>
        (equality.decide? row.1 point).isNone with
      | some row => equality.refusal row.1 point
      | none => equality.refusal point point)
  | true, true =>
    let mass := table.weightWhere fun value => equality.decide? value point == some true
    let base := reference.weightWhere fun value => equality.decide? value point == some true
    match testFound : equality.test? point with
    | none => .error "a support point of the table has no test in Church code"
    | some test =>
      match positive : base.positive?, null : mass.positive? with
      | some true, _ =>
          let density := Finite.NNTerm.div mass base
          match valueFound : (Finite.quoteNN? density.val : Option ([result] ⊢ ℝ≥0)) with
          | none => .error s!"the density {Finite.Term.render density.val} has no quotation as Church code"
          | some value =>
              .ok ⟨{ point, density, test, value
                     testPure := equality.test?_pure testFound
                     valuePure := (Finite.quoteNN?_denote density valueFound).1
                     test_iff := equality.test?_iff testFound
                     value_eval := fun _ input =>
                       (Finite.quoteNN?_denote density valueFound).2 (input, ()) },
                by
                  show _ = ENNReal.mul _ (ENNReal.finite density.denote)
                  rw [weightAt equality table point tableDecided,
                    weightAt equality reference point referenceDecided,
                    ENNReal.finite_mul_finite, Finite.NNTerm.denote_div,
                    NNReal.mul_div_cancel _ ((NNReal.zero_lt_iff_ne_zero _).mp
                      (show NNReal.lt NNReal.zero base.denote from
                        (Finite.NNTerm.positive?_sound positive).mp rfl))]⟩
      | some false, some false =>
          match valueFound : (Finite.quoteNN? Finite.NNTerm.zero.val : Option ([result] ⊢ ℝ≥0)) with
          | none => .error "zero has no quotation as Church code"
          | some value =>
              .ok ⟨{ point, density := Finite.NNTerm.zero, test, value
                     testPure := equality.test?_pure testFound
                     valuePure := (Finite.quoteNN?_denote _ valueFound).1
                     test_iff := equality.test?_iff testFound
                     value_eval := fun _ input =>
                       (Finite.quoteNN?_denote _ valueFound).2 (input, ()) },
                by
                  show _ = ENNReal.mul _ (ENNReal.finite Finite.NNTerm.zero.denote)
                  rw [weightAt equality table point tableDecided,
                    eq_zero_of_not_positive null, finite_zero, ENNReal.mul_zero]
                  rfl⟩
      | some false, _ =>
          .error s!"the reference has no mass at {equality.render point}, where the program has mass {Finite.Term.render mass.val}"
      | none, _ =>
          .error s!"the term evaluator cannot decide whether the reference's mass {Finite.Term.render base.val} is positive at precision 2^-{Finite.Term.precision}"

/-- The support of a table: one value per class of decided-equal values, in
the order the rows first reach it. -/
def support {result : Ty} {resultType : FirstOrder result} (equality : FiniteEquality resultType)
    (table : Finite.Table (result.denote Finite.base)) : List (result.denote Finite.base) :=
  table.weights.foldl (fun points row =>
    if points.any fun point => equality.decide? row.1 point == some true then points
    else points ++ [row.1]) []

/-- Every pair of entries is decided different. -/
def separated {result : Ty} {resultType : FirstOrder result} (equality : FiniteEquality resultType) :
    List (DensityEntry resultType) → Bool
  | [] => true
  | entry :: rest =>
      (rest.all fun other => equality.decide? entry.point other.point == some false) &&
        separated equality rest

@[trust_claim] theorem separated_pairwise {result : Ty} {resultType : FirstOrder result}
    (equality : FiniteEquality resultType) :
    (entries : List (DensityEntry resultType)) → separated equality entries = true →
      entries.Pairwise fun left right =>
        Finite.embed resultType left.point ≠ Finite.embed resultType right.point
  | [], _ => List.Pairwise.nil
  | entry :: rest, checked => by
      simp only [separated, Bool.and_eq_true] at checked
      refine List.Pairwise.cons (fun other member equal => ?_)
        (separated_pairwise equality rest checked.2)
      have decided := List.all_eq_true.mp checked.1 other member
      simp only [beq_iff_eq] at decided
      exact Bool.false_ne_true ((equality.decide?_sound decided).mp equal)

/-- Every row of a table is decided equal to some entry's point. -/
def covers {result : Ty} {resultType : FirstOrder result} (equality : FiniteEquality resultType)
    (table : Finite.Table (result.denote Finite.base)) (entries : List (DensityEntry resultType)) :
    Bool :=
  table.weights.all fun row =>
    entries.any fun entry => equality.decide? row.1 entry.point == some true

private theorem weightWhere_false {α : Type} (table : Finite.Table α) :
    table.weightWhere (fun _ => false) = Finite.NNTerm.zero := by
  cases table with
  | mk weights =>
    induction weights with
    | nil => rfl
    | cons head tail induction => exact induction

@[trust_claim] theorem covers_outside {result : Ty} {resultType : FirstOrder result}
    (equality : FiniteEquality resultType) (table : Finite.Table (result.denote Finite.base))
    (entries : List (DensityEntry resultType)) (covered : covers equality table entries = true)
    (point : result.denote Semantics.base)
    (outside : ∀ entry ∈ entries, point ≠ Finite.embed resultType entry.point) :
    Finite.embedTable resultType table (Set.singleton point) = ENNReal.zero := by
  rw [Finite.embedTable, Finite.Table.toMeasure_map_weightWhere _ _ _
    (resultType.singleton_measurable point) (fun _ => false) fun row member => ?_,
    weightWhere_false, finite_zero]
  refine iff_of_false (fun equal => ?_) Bool.false_ne_true
  obtain ⟨entry, entryMember, decided⟩ := List.any_eq_true.mp (List.all_eq_true.mp covered row member)
  simp only [beq_iff_eq] at decided
  exact outside entry entryMember
    ((show Finite.embed resultType row.1 = point from equal).symm.trans
      ((equality.decide?_sound decided).mpr rfl))

/-- Check the density of a table against a reference: an entry at each point
of the table's support, decided different from each other, covering every row
of the table. -/
@[trust_claim] def densityTable? {result : Ty} {resultType : FirstOrder result}
    (equality : FiniteEquality resultType)
    (table reference : Finite.Table (result.denote Finite.base)) :
    Except String (DensityTable resultType table reference) := do
  let checked ← (support equality table).mapM (entry? equality table reference)
  let entries := checked.map Subtype.val
  match distinct : separated equality entries, covered : covers equality table entries with
  | true, true => return {
      entries, total := equality.total
      distinct := separated_pairwise equality entries distinct
      law := fun entry member => by
        obtain ⟨found, _, same⟩ := List.mem_map.mp member
        subst same
        exact found.property
      outside := covers_outside equality table entries covered }
  | false, _ => .error (match entries.findSome? fun entry =>
        (entries.find? fun other => equality.decide? entry.point other.point == none).map
          fun other => equality.refusal entry.point other.point with
      | some line => line
      | none => "two support points of the table are decided to be the same value")
  | true, false => .error (match table.weights.findSome? fun row =>
        (entries.find? fun entry => equality.decide? row.1 entry.point == none).map
          fun entry => equality.refusal row.1 entry.point with
      | some line => line
      | none => "a row of the table is decided different from every support point")

/-- Derive a density of a source's exact table against a reference table. A
program the term evaluator refuses is refused, in one line. -/
@[trust_claim] def deriveDensity {grade : Grade} {result : Ty} {resultType : FirstOrder result}
    (equality : FiniteEquality resultType) (source : Ch.Code [] grade result)
    (reference : Finite.Table (result.denote Finite.base))
    (interpreted : Nonempty (Interpretation FirstOrderContext.nil resultType source) := by
      first
        | exact ⟨RePPL.Ch.Semantics.Interpretation.ofBuildable RePPL.Ch.Semantics.FirstOrderContext.nil _ _⟩
        | exact RePPL.Ag.normalizedInterpreted _ _) :
    Except String (DensityAnswer source reference resultType) :=
  match equation : (Finite.table? source () : Option _) with
  | none => .error (exactRefusal source)
  | some table => do
      let densities ← densityTable? equality table reference
      return exactDensity source equation reference densities interpreted

/-- Derive a ratio: the density of a source against the exact table of a
reference program. -/
@[trust_claim] def deriveRatio {grade referenceGrade : Grade} {result : Ty} {resultType : FirstOrder result}
    (equality : FiniteEquality resultType) (source : Ch.Code [] grade result)
    (referenceSource : Ch.Code [] referenceGrade result)
    (interpreted : Nonempty (Interpretation FirstOrderContext.nil resultType source) := by
      first
        | exact ⟨RePPL.Ch.Semantics.Interpretation.ofBuildable RePPL.Ch.Semantics.FirstOrderContext.nil _ _⟩
        | exact RePPL.Ag.normalizedInterpreted _ _) :
    Except String (FiniteDensityRatio source referenceSource resultType) :=
  match equation : (Finite.table? referenceSource () : Option _) with
  | none => .error (exactRefusal referenceSource)
  | some reference => do
      let answer ← deriveDensity equality source reference interpreted
      return ⟨reference, fun interpretation => Finite.sound interpretation equation, answer⟩

end RePPL.Ag
