import RePPL.Ch.Finite.Sound.Product
import RePPL.Ch.Finite.Sound.Law
import RePPL.Ch.Semantics.Uniform
import RePPL.Ch.Renaming
import Problib.Measure.Uniform.Band
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! # A Uniform draw read through decided thresholds

The evaluator integrates a Uniform draw exactly when the draw is consumed only
by comparisons that split the unit interval at a threshold: against a literal,
or as the draw times a draw-free real against a draw-free real. A threshold is
a term, and the evaluator splits at it only where the comparisons that place
it are decided. It splits the interval at each threshold an `ite` tree
compares at, and reads each leaf, which no longer mentions the draw, at the
width of its band. This module proves that reading is the uniform law's own:
over every band, the uniform mass of the samples whose value lands in a region
is the evaluated table's mass of that region.

A scaled comparison holds exactly below or exactly above its threshold
(`headSplit?_sound`). A band is split at the threshold with the threshold
itself as a null set (`band_split_mass`), so a strict test that fails at its
own threshold is read the same as one that holds there.

A leaf that does not mention the draw is the weakening of the leaf with the
draw dropped, so it evaluates to the same value at every sample.
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite

open RePPL.Ch.Semantics
open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction Problib.Probability

/-! ### A dropped binder was never read -/

/-- A value that does not read the newest binder evaluates the same at every
value of it. -/
@[trust_claim] theorem eval_of_dropHead? {context : Ctx} {bound : Ty} {judgment : Judgment}
    {phrase : Phrase (bound :: context) judgment} {dropped : Phrase context judgment}
    (defined : dropHead? phrase = some dropped) (pure : Pure phrase)
    (droppedPure : Pure dropped) :
    JDen.comap Semantics.base (fun (input : Env Semantics.base (bound :: context)) => input.2)
        (dropped.eval Semantics.base droppedPure) =
      phrase.eval Semantics.base pure := by
  have weakened := weaken_of_dropHead? defined
  subst weakened
  have renamed := Phrase.eval_rename Semantics.base dropped (Renaming.weaken bound) pure
  rw [renamed]
  cases judgment <;> first
    | rfl
    | (funext input
       exact congrArg (dropped.eval Semantics.base droppedPure)
        (Renaming.eval_tail Semantics.base input.1 input.2).symm)

/-- A successful leaf is an accepted pure value with the draw removed. -/
private theorem uniformLeaf_some {context : Ctx} {ty : Ty} (exact : Env base context)
    {value : (context, 𝕀) ⊢ ty} {output : ty.denote base}
    (found : uniformLeaf exact value = some output) :
    ∃ dropped : context ⊢ ty, ∃ readable : Pure dropped,
      dropHead? value = some dropped ∧ accepts dropped readable exact = true ∧
        output = dropped.eval base readable exact := by
  unfold uniformLeaf at found
  revert found
  cases droppedFound : dropHead? value with
  | none => intro found; cases found
  | some dropped =>
  intro found
  dsimp only [bind, Option.bind] at found
  by_cases readable : Pure dropped
  · rw [dite_eq_left readable] at found
    cases accepted : accepts dropped readable exact
    · rw [accepted, ite_eq_right Bool.false_ne_true] at found
      cases found
    · rw [accepted, ite_eq_left rfl] at found
      cases found
      exact ⟨dropped, readable, rfl, accepted, rfl⟩
  · rw [dite_eq_right readable] at found
    cases found

/-- A related leaf is constant in the removed draw, also at function types. -/
@[trust_claim] theorem uniformLeaf_related {context : Ctx} {ty : Ty}
    (exact : Env base context) (semantic : (HigherOrder.environment context).Carrier)
    (inputs : InputsRelated context exact semantic) {value : (context, 𝕀) ⊢ ty}
    (pure : Pure value) {output : ty.denote base} (found : uniformLeaf exact value = some output) :
    ∃ point, ValueRelated ty output point ∧ ∀ sample : UnitInterval,
      HigherOrder.meaning value pure (sample, semantic) = point := by
  obtain ⟨dropped, readable, droppedFound, accepted, rfl⟩ := uniformLeaf_some exact found
  refine ⟨HigherOrder.meaning dropped readable semantic,
    eval_value_related dropped readable exact semantic inputs accepted, ?_⟩
  have weakened := weaken_of_dropHead? droppedFound
  subst weakened
  intro sample
  exact HigherOrder.meaning_rename_at dropped readable (Renaming.weaken _) _ semantic
    (fun _ => rfl)

private theorem uniformLeaf_raw_eval {context : Ctx} {ty : Ty} (result : FirstOrder ty)
    (exact : Env base context) (raw : Env Semantics.base context)
    (represented : EnvRepresents context exact (EnvCert.trusted context) raw)
    {value : (context, 𝕀) ⊢ ty} (pure : Pure value) {output : ty.denote base}
    (found : uniformLeaf exact value = some output) (sample : UnitInterval) :
    value.eval Semantics.base pure (sample, raw) = embed result output := by
  obtain ⟨dropped, readable, droppedFound, accepted, rfl⟩ := uniformLeaf_some exact found
  rw [← eval_of_dropHead? droppedFound pure readable]
  apply (represents_iff_embed result _ _).mp
  obtain ⟨cert, certFound, full | free⟩ := accepts_cases accepted
  · exact Cert.represents_trusted_of_full _ _ cert _ full
      (eval_represents dropped readable exact (EnvCert.trusted context) raw represented cert certFound)
  · exact represents_trusted_of_comparisonFree dropped readable free exact raw represented

/-- The first-order leaf reading is a specialization of the trusted leaf bridge. -/
theorem uniformLeaf_eval {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (exact : Env base context) {value : (context, 𝕀) ⊢ ty} (pure : Pure value)
    {output : ty.denote base} (found : uniformLeaf exact value = some output)
    (sample : UnitInterval) :
    value.eval Semantics.base pure (sample, embedEnv environment exact) = embed result output :=
  uniformLeaf_raw_eval result exact _ (envRepresents_embedEnv environment exact) pure found sample

/-- A leaf the reader reads is admitted: it is the weakening of an admitted
value. -/
private theorem uniformLeaf_pure {context : Ctx} {ty : Ty} {exact : Env base context}
    {value : (context, 𝕀) ⊢ ty} {output : ty.denote base}
    (found : uniformLeaf exact value = some output) : Pure value := by
  obtain ⟨dropped, readable, droppedFound, _, _⟩ := uniformLeaf_some exact found
  rw [← weaken_of_dropHead? droppedFound]
  exact (dropped.admitted_rename _).trans readable

/-! ### Bands of the unit interval -/

/-- The uniform mass of a band inside the unit interval is its width. -/
private theorem uniform01_band (lower upper : Carrier)
    (lowerNonnegative : Dedekind.le Dedekind.zero lower) (ordered : Dedekind.le lower upper)
    (atMostOne : Dedekind.le upper Dedekind.one) :
    uniform01 (unitBand lower upper) = ENNReal.ofReal (Dedekind.sub upper lower) := by
  have below : Set.inter
      (fun value : UnitInterval => Dedekind.lt value.val upper)
      (fun value => Dedekind.lt value.val lower) =
      fun value => Dedekind.lt value.val lower := by
    apply Set.ext
    intro value
    exact ⟨fun member => member.2, fun member => ⟨Dedekind.lt_of_lt_of_le member ordered, member⟩⟩
  have band : Set.difference
      (fun value : UnitInterval => Dedekind.lt value.val upper)
      (fun value => Dedekind.lt value.val lower) = unitBand lower upper := by
    apply Set.ext
    intro value
    exact ⟨fun member => ⟨not_lt_iff_le.mp member.2, member.1⟩,
      fun member => ⟨member.2, not_lt_iff_le.mpr member.1⟩⟩
  have partition := uniform01.inter_add_difference
    (fun value : UnitInterval => Dedekind.lt value.val upper)
    (right := fun value => Dedekind.lt value.val lower)
    (unitInclusion_measurable (measurable_iio lower))
  rw [below, band, uniform01_real_initial _ atMostOne,
    uniform01_real_initial _ (Dedekind.le_trans ordered atMostOne)] at partition
  apply ENNReal.add_left_cancel_of_finite (ENNReal.ofReal_finite lower)
  rw [partition, ← ENNReal.ofReal_add lowerNonnegative (Dedekind.sub_nonnegative ordered),
    Dedekind.add_sub_cancel]

/-- An empty band holds no mass, and the evaluator returns the zero table. -/
private theorem empty_mass {α : Type} (space : Space α) (other : Set UnitInterval)
    {lower upper : Carrier} (ordered : Dedekind.le upper lower) (region : Set α) :
    uniform01 (Set.inter (unitBand lower upper) other) =
      (0 : Table α).toMeasure space region := by
  have empty : Set.inter (unitBand lower upper) other = Set.empty := by
    rw [unitBand_empty ordered]
    apply Set.ext
    intro value
    exact ⟨fun member => member.1.elim, fun member => member.elim⟩
  rw [empty, Measure.empty_apply]
  exact (Measure.zero_apply _).symm

/-- Every value but an `ite` is one decoder leaf. -/
private theorem uniformValueTable?_shape {context : Ctx} {ty : Ty} (value : context ⊢ ty) :
    (∃ condition left right, value = .ite condition left right) ∨
      uniformValueTable? value = decoderLeaf value := by
  cases value <;> first
    | exact Or.inl ⟨_, _, _, rfl⟩
    | exact Or.inr rfl

/-- The width of a nonempty band is the real distance between its ends. -/
private theorem ofReal_bandWidth (lower upper : Term)
    (nonempty : Term.le? upper lower = some false) :
    ENNReal.finite (bandWidth lower upper nonempty).denote =
      ENNReal.ofReal (Dedekind.sub upper.denote lower.denote) := by
  have nonnegative : Dedekind.le Dedekind.zero (Dedekind.sub upper.denote lower.denote) := by
    have width := (bandWidth lower upper nonempty).property
    rwa [show (bandWidth lower upper nonempty).val = Term.difference upper lower from rfl,
      Term.denote_difference] at width
  rw [ENNReal.ofReal_of_nonnegative nonnegative]
  apply congrArg ENNReal.finite
  apply NNReal.ext
  exact Term.denote_difference upper lower

/-- A leaf the decoder reads is one value at every sample, so its band carries
all of its width to one point. -/
private theorem decoderLeaf_represents {context : Ctx} {ty : Ty}
    (exact : Env base context) (semantic : (HigherOrder.environment context).Carrier)
    (inputs : InputsRelated context exact semantic) (value : (context, 𝕀) ⊢ ty)
    (interpretable : HigherOrder.Interpretable value)
    (lower upper : Term) (lowerNonnegative : Dedekind.le Dedekind.zero lower.denote)
    (atMostOne : Dedekind.le upper.denote Dedekind.one) {table : Table (ty.denote base)}
    (defined : decoderLeaf value (uniformLeaf exact) lower upper = some table) :
    ∃ semanticTable, RowsRelated ty table semanticTable ∧
      ∀ region, (HigherOrder.space ty).toMeasurable.Measurable region →
        uniform01 (Set.inter (unitBand lower.denote upper.denote)
          fun sample => region (HigherOrder.interpret value interpretable (sample, semantic))) =
            semanticTable.toMeasure (HigherOrder.space ty).toMeasurable region := by
  simp only [decoderLeaf] at defined
  split at defined
  · rename_i emptyFound
    cases defined
    exact ⟨0, .nil, fun region _ => empty_mass _ _ ((Term.le?_sound emptyFound).mp rfl) region⟩
  · rename_i emptyFound
    obtain ⟨output, leafFound, rfl⟩ := Option.map_eq_some_iff.mp defined
    obtain ⟨point, related, constant⟩ := uniformLeaf_related exact semantic inputs (uniformLeaf_pure leafFound) leafFound
    refine ⟨⟨[(point, bandWidth lower upper emptyFound)]⟩, .cons ⟨rfl, related⟩ .nil, ?_⟩
    intro region regionMeasurable
    have nonempty : Dedekind.lt lower.denote upper.denote :=
      Dedekind.lt_of_not_le fun ordered =>
        Bool.false_ne_true ((Term.le?_sound emptyFound).mpr ordered)
    have reads : (fun sample : UnitInterval =>
        region (HigherOrder.interpret value interpretable (sample, semantic))) = fun _ => region point :=
      funext fun sample => congrArg region (constant sample)
    change _ = Measure.add (Measure.smul (ENNReal.finite (bandWidth lower upper emptyFound).denote)
      (Measure.dirac (HigherOrder.space ty).toMeasurable point)) (Measure.zero _) region
    rw [reads, Measure.add_zero, Measure.smul_apply_measurable _ _ @regionMeasurable,
      Measure.dirac_apply _ _ @regionMeasurable, ofReal_bandWidth]
    by_cases member : region point
    · have whole : Set.inter (unitBand lower.denote upper.denote)
          (fun _ => region point) = unitBand lower.denote upper.denote :=
        Set.ext fun _ => ⟨fun inside => inside.1, fun inside => ⟨inside, member⟩⟩
      rw [whole, uniform01_band _ _ lowerNonnegative (Dedekind.le_of_lt nonempty) atMostOne,
        ite_eq_left member, ENNReal.mul_one]
    · have empty : Set.inter (unitBand lower.denote upper.denote)
          (fun _ => region point) = Set.empty :=
        Set.ext fun _ => ⟨fun inside => member inside.2, fun inside => inside.elim⟩
      rw [empty, Measure.empty_apply, ite_eq_right member, ENNReal.mul_zero]
  · cases defined

/-! ### Scaled comparisons of the draw -/

/-- A positive factor preserves strict order in both directions. -/
private theorem mul_lt_mul_positive_right_iff {left right factor : Carrier}
    (positive : Dedekind.lt Dedekind.zero factor) :
    Dedekind.lt (Dedekind.mul left factor) (Dedekind.mul right factor) ↔
      Dedekind.lt left right := by
  constructor
  · intro scaled
    refine ⟨?_, fun reverse => scaled.2 (Dedekind.mul_le_mul_nonnegative_right reverse positive.1)⟩
    rcases Dedekind.le_total left right with ordered | reverse
    · exact ordered
    · exact False.elim (scaled.2 (Dedekind.mul_le_mul_nonnegative_right reverse positive.1))
  · intro less
    exact Dedekind.mul_lt_mul_positive_right less positive

/-- A negative factor reverses strict order in both directions. -/
private theorem mul_lt_mul_negative_right_iff {left right factor : Carrier}
    (negative : Dedekind.lt factor Dedekind.zero) :
    Dedekind.lt (Dedekind.mul left factor) (Dedekind.mul right factor) ↔
      Dedekind.lt right left := by
  rw [← Dedekind.neg_lt_neg_iff, ← Dedekind.mul_neg, ← Dedekind.mul_neg]
  exact mul_lt_mul_positive_right_iff (Dedekind.neg_positive_of_negative negative)

private theorem nonzero_of_lt {factor : Carrier} (strict : Dedekind.lt Dedekind.zero factor ∨
    Dedekind.lt factor Dedekind.zero) : factor ≠ Dedekind.zero := by
  intro zero
  subst zero
  rcases strict with strict | strict <;> exact Dedekind.lt_irrefl _ strict

/-- Under a positive scale, the scaled sample is below the bound exactly below
the threshold, and above it exactly above. -/
private theorem scaled_lt_iff {scale : Carrier} (bound : Carrier)
    (positive : Dedekind.lt Dedekind.zero scale) (sample : Carrier) :
    (Dedekind.lt (Dedekind.mul sample scale) bound ↔
      Dedekind.lt sample (Dedekind.div bound scale)) ∧
    (Dedekind.lt bound (Dedekind.mul sample scale) ↔
      Dedekind.lt (Dedekind.div bound scale) sample) := by
  have cancel := Dedekind.div_mul_cancel bound (nonzero_of_lt (Or.inl positive))
  constructor
  · conv => lhs; rw [← cancel]
    exact mul_lt_mul_positive_right_iff positive
  · conv => lhs; rw [← cancel]
    exact mul_lt_mul_positive_right_iff positive

/-- Under a negative scale, the comparisons turn around. -/
private theorem scaled_lt_iff_of_negative {scale : Carrier} (bound : Carrier)
    (negative : Dedekind.lt scale Dedekind.zero) (sample : Carrier) :
    (Dedekind.lt (Dedekind.mul sample scale) bound ↔
      Dedekind.lt (Dedekind.div bound scale) sample) ∧
    (Dedekind.lt bound (Dedekind.mul sample scale) ↔
      Dedekind.lt sample (Dedekind.div bound scale)) := by
  have cancel := Dedekind.div_mul_cancel bound (nonzero_of_lt (Or.inr negative))
  constructor
  · conv => lhs; rw [← cancel]
    exact mul_lt_mul_negative_right_iff negative
  · conv => lhs; rw [← cancel]
    exact mul_lt_mul_negative_right_iff negative

/-- A scale that is neither positive nor negative is zero. -/
private theorem zero_of_neither {scale : Carrier}
    (notPositive : ¬Dedekind.lt Dedekind.zero scale)
    (notNegative : ¬Dedekind.lt scale Dedekind.zero) : scale = Dedekind.zero :=
  Dedekind.le_antisymm (not_lt_iff_le.mp notPositive) (not_lt_iff_le.mp notNegative)

/-! ### Splits of the unit interval -/

/-- What a split promises about a condition at each sample: that it holds
exactly below the threshold, exactly above it, or everywhere the same. -/
def SplitReads : HeadSplit → (UnitInterval → Bool) → Prop
  | .below threshold, holds => ∀ sample, holds sample = true ↔
      Dedekind.lt sample.val threshold.denote
  | .above threshold, holds => ∀ sample, holds sample = true ↔
      Dedekind.lt threshold.denote sample.val
  | .constant value, holds => ∀ sample, holds sample = value

private theorem boolIndicator_true {alpha : Type} (region : Set alpha) (input : alpha) :
    boolIndicator region input = true ↔ region input :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

private theorem lt_zero_sound {term : Term} {answer : Bool}
    (decided : Term.lt? (.rat 0) term = some answer) :
    answer = true ↔ Dedekind.lt Dedekind.zero term.denote := by
  have sound := Term.lt?_sound _ _ answer decided
  rwa [Term.denote_rat, Dedekind.ofRat_zero] at sound

private theorem lt_zero_sound' {term : Term} {answer : Bool}
    (decided : Term.lt? term (.rat 0) = some answer) :
    answer = true ↔ Dedekind.lt term.denote Dedekind.zero := by
  have sound := Term.lt?_sound _ _ answer decided
  rwa [Term.denote_rat, Dedekind.ofRat_zero] at sound

/-- The split of `u · scale < bound` reads the comparison it came from. -/
private theorem scaledSplit?_reads {scale bound : Term} {split : HeadSplit}
    (found : scaledSplit? scale bound = some split) :
    SplitReads split fun sample =>
      boolIndicator (fun value => Dedekind.lt value bound.denote)
        (Dedekind.mul sample.val scale.denote) := by
  unfold scaledSplit? at found
  dsimp only [bind, Option.bind] at found
  split at found
  · cases found
  rename_i positive positiveFound
  try dsimp only at found
  cases positive
  · rw [ite_eq_right Bool.false_ne_true] at found
    have notPositive : ¬Dedekind.lt Dedekind.zero scale.denote := fun strict =>
      Bool.false_ne_true ((lt_zero_sound positiveFound).mpr strict)
    split at found
    · cases found
    rename_i negative negativeFound
    try dsimp only at found
    cases negative
    · rw [ite_eq_right Bool.false_ne_true] at found
      have notNegative : ¬Dedekind.lt scale.denote Dedekind.zero := fun strict =>
        Bool.false_ne_true ((lt_zero_sound' negativeFound).mpr strict)
      split at found
      · cases found
      rename_i holds holdsFound
      try dsimp only at found
      cases found
      intro sample
      apply Bool.eq_iff_iff.mpr
      rw [boolIndicator_true, zero_of_neither notPositive notNegative, Dedekind.mul_zero]
      exact (lt_zero_sound holdsFound).symm
    · rw [ite_eq_left rfl] at found
      cases found
      intro sample
      rw [boolIndicator_true, Term.denote_quotient]
      exact (scaled_lt_iff_of_negative _ ((lt_zero_sound' negativeFound).mp rfl) _).1
  · rw [ite_eq_left rfl] at found
    cases found
    intro sample
    rw [boolIndicator_true, Term.denote_quotient]
    exact (scaled_lt_iff _ ((lt_zero_sound positiveFound).mp rfl) _).1

/-- The split of `bound < u · scale` reads the comparison it came from. -/
private theorem reversedSplit?_reads {scale bound : Term} {split : HeadSplit}
    (found : reversedSplit? scale bound = some split) :
    SplitReads split fun sample =>
      boolIndicator (fun value => Dedekind.lt value (Dedekind.mul sample.val scale.denote))
        bound.denote := by
  unfold reversedSplit? at found
  dsimp only [bind, Option.bind] at found
  split at found
  · cases found
  rename_i positive positiveFound
  try dsimp only at found
  cases positive
  · rw [ite_eq_right Bool.false_ne_true] at found
    have notPositive : ¬Dedekind.lt Dedekind.zero scale.denote := fun strict =>
      Bool.false_ne_true ((lt_zero_sound positiveFound).mpr strict)
    split at found
    · cases found
    rename_i negative negativeFound
    try dsimp only at found
    cases negative
    · rw [ite_eq_right Bool.false_ne_true] at found
      have notNegative : ¬Dedekind.lt scale.denote Dedekind.zero := fun strict =>
        Bool.false_ne_true ((lt_zero_sound' negativeFound).mpr strict)
      split at found
      · cases found
      rename_i holds holdsFound
      try dsimp only at found
      cases found
      intro sample
      apply Bool.eq_iff_iff.mpr
      rw [boolIndicator_true, zero_of_neither notPositive notNegative, Dedekind.mul_zero]
      exact (lt_zero_sound' holdsFound).symm
    · rw [ite_eq_left rfl] at found
      cases found
      intro sample
      rw [boolIndicator_true, Term.denote_quotient]
      exact (scaled_lt_iff_of_negative _ ((lt_zero_sound' negativeFound).mp rfl) _).2
  · rw [ite_eq_left rfl] at found
    cases found
    intro sample
    rw [boolIndicator_true, Term.denote_quotient]
    exact (scaled_lt_iff _ ((lt_zero_sound positiveFound).mp rfl) _).2

/-- The split the decoder reads off a condition is what the condition says at
every sample. -/
private theorem headSplit?_sound {context : Ctx} (exact : Env base context) (raw : Env Semantics.base context)
    (represented : EnvRepresents context exact (EnvCert.trusted context) raw) {condition : (context, 𝕀) ⊢ 𝔹}
    (pure : Pure condition) {split : HeadSplit}
    (found : headSplit? (uniformLeaf exact) condition = some split) :
    SplitReads split fun sample =>
      condition.eval Semantics.base pure (sample, raw) := by
  cases condition <;> try (cases found; done)
  rename_i left right op
  cases op
  case intervalLt =>
    cases left <;> try (cases found; done)
    rename_i boundVar
    cases boundVar <;> try (cases found; done)
    cases right <;> try (cases found; done)
    cases found
    intro sample
    exact @decide_eq_true_iff _ (Classical.propDecidable _)
  case realLt =>
    simp only [headSplit?] at found
    cases leftScale : drawScale? left with
    | some scale =>
        rw [leftScale] at found
        have shape := drawScale?_some leftScale
        subst shape
        cases readScale : uniformLeaf exact scale with
        | none => simp [readScale] at found
        | some scaleValue =>
        cases readBound : uniformLeaf exact right with
        | none => simp [readScale, readBound] at found
        | some boundValue =>
        simp only [readScale, readBound, Option.bind_eq_bind, Option.bind_some] at found
        have scaleReads := uniformLeaf_raw_eval .real exact raw represented
          (Pure.right (Pure.left pure)) readScale
        have boundReads := uniformLeaf_raw_eval .real exact raw represented (Pure.right pure) readBound
        have evaluated : (fun sample : UnitInterval =>
            (Phrase.realLt (.realMul (.intervalToReal (.var .head)) scale) right).eval
              Semantics.base pure (sample, raw)) =
            fun sample => boolIndicator
              (fun value => Dedekind.lt value boundValue.denote)
              (Dedekind.mul sample.val scaleValue.denote) := by
          funext sample
          simp only [Phrase.eval]
          rw [scaleReads sample, boundReads sample]
          rfl
        rw [evaluated]
        exact scaledSplit?_reads found
    | none =>
        rw [leftScale] at found
        cases rightScale : drawScale? right with
        | none => rw [rightScale] at found; cases found
        | some scale =>
        rw [rightScale] at found
        have shape := drawScale?_some rightScale
        subst shape
        cases readScale : uniformLeaf exact scale with
        | none => simp [readScale] at found
        | some scaleValue =>
        cases readBound : uniformLeaf exact left with
        | none => simp [readScale, readBound] at found
        | some boundValue =>
        simp only [readScale, readBound, Option.bind_eq_bind, Option.bind_some] at found
        have scaleReads := uniformLeaf_raw_eval .real exact raw represented
          (Pure.right (Pure.right pure)) readScale
        have boundReads := uniformLeaf_raw_eval .real exact raw represented (Pure.left pure) readBound
        have evaluated : (fun sample : UnitInterval =>
            (Phrase.realLt left (.realMul (.intervalToReal (.var .head)) scale)).eval
              Semantics.base pure (sample, raw)) =
            fun sample => boolIndicator
              (fun value => Dedekind.lt value (Dedekind.mul sample.val scaleValue.denote))
              boundValue.denote := by
          funext sample
          simp only [Phrase.eval]
          rw [scaleReads sample, boundReads sample]
          rfl
        rw [evaluated]
        exact reversedSplit?_reads found
  -- `headSplit?` reads no other comparison, so its last arm refuses.
  all_goals cases found

/-- A condition the head reader splits at reads only admitted leaves, so it is
admitted. -/
private theorem headSplit?_pure {context : Ctx} (exact : Env base context)
    {condition : (context, 𝕀) ⊢ 𝔹} {split : HeadSplit}
    (found : headSplit? (uniformLeaf exact) condition = some split) : Pure condition := by
  cases condition <;> try (cases found; done)
  rename_i left right op
  cases op
  case intervalLt =>
    cases left <;> try (cases found; done)
    rename_i boundVar
    cases boundVar <;> try (cases found; done)
    cases right <;> try (cases found; done)
    rfl
  case realLt =>
    simp only [headSplit?] at found
    cases leftScale : drawScale? left with
    | some scale =>
        rw [leftScale] at found
        obtain rfl := drawScale?_some leftScale
        cases readScale : uniformLeaf exact scale with
        | none => simp [readScale] at found
        | some _ =>
        cases readBound : uniformLeaf exact right with
        | none => simp [readScale, readBound] at found
        | some _ =>
        simp [Pure, Phrase.admitted, Ty.total, uniformLeaf_pure readScale, uniformLeaf_pure readBound]
    | none =>
        rw [leftScale] at found
        cases rightScale : drawScale? right with
        | none => rw [rightScale] at found; cases found
        | some scale =>
        rw [rightScale] at found
        obtain rfl := drawScale?_some rightScale
        cases readScale : uniformLeaf exact scale with
        | none => simp [readScale] at found
        | some _ =>
        cases readBound : uniformLeaf exact left with
        | none => simp [readScale, readBound] at found
        | some _ =>
        simp [Pure, Phrase.admitted, Ty.total, uniformLeaf_pure readScale, uniformLeaf_pure readBound]
  all_goals cases found

/-- The split reads the actual quasi-Borel condition at the related input. -/
private theorem headSplit?_related {context : Ctx} (exact : Env base context)
    (semantic : (HigherOrder.environment context).Carrier) (inputs : InputsRelated context exact semantic)
    {condition : (context, 𝕀) ⊢ 𝔹} (pure : Pure condition) {split : HeadSplit}
    (found : headSplit? (uniformLeaf exact) condition = some split) :
    SplitReads split fun sample => HigherOrder.meaning condition pure (sample, semantic) := by
  obtain ⟨raw, represented, related⟩ := inputs
  have agrees : (fun sample : UnitInterval => HigherOrder.meaning condition pure (sample, semantic)) =
      fun sample => condition.eval Semantics.base pure (sample, raw) :=
    funext fun sample => HigherOrder.meaning_related condition pure _ _ ⟨rfl, related⟩
  rw [agrees]
  exact headSplit?_sound exact raw represented pure found

/-! ### Splitting a band -/

/-- The samples at one real level carry no uniform mass. -/
theorem level_null (threshold : Carrier) :
    uniform01.NullSet (fun sample : UnitInterval => sample.val = threshold) := by
  by_cases inside : unitSet threshold
  · apply Measure.NullSet.mono
      (show uniform01.NullSet (Set.singleton ⟨_, inside⟩) from uniform01_singleton _)
    intro sample level
    exact Subtype.ext level
  · apply uniform01.null_empty.mono
    intro sample level
    exact inside (level ▸ sample.property)

/-- The smaller of two terms bounds exactly what both bound, and is at most
the first. -/
private theorem min?_spec {upper threshold smaller : Term}
    (found : Term.min? upper threshold = some smaller) :
    (∀ value, Dedekind.lt value smaller.denote ↔
      Dedekind.lt value upper.denote ∧ Dedekind.lt value threshold.denote) ∧
    Dedekind.le smaller.denote upper.denote := by
  unfold Term.min? at found
  cases decided : Term.lt? upper threshold with
  | none => rw [decided] at found; cases found
  | some less =>
  rw [decided] at found
  cases found
  have sound := Term.lt?_sound _ _ less decided
  cases less
  · have ordered : Dedekind.le threshold.denote upper.denote :=
      not_lt_iff_le.mp fun strict => Bool.false_ne_true (sound.mpr strict)
    exact ⟨fun value => ⟨fun below => ⟨Dedekind.lt_of_lt_of_le below ordered, below⟩,
      fun below => below.2⟩, ordered⟩
  · have strict := sound.mp rfl
    exact ⟨fun value => ⟨fun below => ⟨below, Dedekind.lt_of_lt_of_le below strict.1⟩,
      fun below => below.1⟩, Dedekind.le_refl _⟩

/-- The larger of two terms is bounded exactly by what bounds both, and is at
least the first. -/
private theorem max?_spec {lower threshold larger : Term}
    (found : Term.max? lower threshold = some larger) :
    (∀ value, Dedekind.le larger.denote value ↔
      Dedekind.le lower.denote value ∧ Dedekind.le threshold.denote value) ∧
    Dedekind.le lower.denote larger.denote := by
  unfold Term.max? at found
  cases decided : Term.lt? lower threshold with
  | none => rw [decided] at found; cases found
  | some less =>
  rw [decided] at found
  cases found
  have sound := Term.lt?_sound _ _ less decided
  cases less
  · have ordered : Dedekind.le threshold.denote lower.denote :=
      not_lt_iff_le.mp fun strict => Bool.false_ne_true (sound.mpr strict)
    exact ⟨fun value => ⟨fun above => ⟨above, Dedekind.le_trans ordered above⟩,
      fun above => above.1⟩, Dedekind.le_refl _⟩
  · have strict := sound.mp rfl
    exact ⟨fun value => ⟨fun above => ⟨Dedekind.le_trans strict.1 above, above⟩,
      fun above => above.2⟩, strict.1⟩

/-- A band splits at a threshold into the samples below it and those above it.
The threshold itself has no uniform mass, so each side need only agree with
the band's integrand away from it. -/
private theorem band_split_mass (lower upper threshold below above : Carrier)
    (belowSpec : ∀ value, Dedekind.lt value below ↔
      Dedekind.lt value upper ∧ Dedekind.lt value threshold)
    (aboveSpec : ∀ value, Dedekind.le above value ↔
      Dedekind.le lower value ∧ Dedekind.le threshold value)
    (inside first second : Set UnitInterval)
    (belowReads : ∀ sample : UnitInterval, Dedekind.lt sample.val threshold →
      (inside sample ↔ first sample))
    (aboveReads : ∀ sample : UnitInterval, Dedekind.lt threshold sample.val →
      (inside sample ↔ second sample)) :
    uniform01 (Set.inter (unitBand lower upper) inside) =
      ENNReal.add (uniform01 (Set.inter (unitBand lower below) first))
        (uniform01 (Set.inter (unitBand above upper) second)) := by
  have split := uniform01.inter_add_difference
    (Set.inter (unitBand lower upper) inside)
    (right := fun sample : UnitInterval => Dedekind.lt sample.val threshold)
    (unitInclusion_measurable (measurable_iio _))
  rw [← split]
  congr 1
  · congr 1
    apply Set.ext
    intro sample
    constructor
    · intro ⟨⟨⟨lowerLe, upperLt⟩, member⟩, thresholdLt⟩
      exact ⟨⟨lowerLe, (belowSpec _).mpr ⟨upperLt, thresholdLt⟩⟩,
        (belowReads sample thresholdLt).mp member⟩
    · intro ⟨⟨lowerLe, upperLt⟩, member⟩
      have both := (belowSpec _).mp upperLt
      exact ⟨⟨⟨lowerLe, both.1⟩, (belowReads sample both.2).mpr member⟩, both.2⟩
  · apply Measure.measure_eq_of_null_difference
    · apply (level_null threshold).mono
      intro sample ⟨⟨⟨⟨lowerLe, upperLt⟩, member⟩, notBelow⟩, outside⟩
      have atLeast := not_lt_iff_le.mp notBelow
      apply Dedekind.le_antisymm _ atLeast
      apply not_lt_iff_le.mp
      intro strict
      exact outside ⟨⟨(aboveSpec _).mpr ⟨lowerLe, atLeast⟩, upperLt⟩,
        (aboveReads sample strict).mp member⟩
    · apply (level_null threshold).mono
      intro sample ⟨⟨⟨lowerLe, upperLt⟩, member⟩, outside⟩
      have both := (aboveSpec _).mp lowerLe
      apply Dedekind.le_antisymm _ both.2
      apply not_lt_iff_le.mp
      intro strict
      exact outside ⟨⟨⟨both.1, upperLt⟩, (aboveReads sample strict).mpr member⟩,
        not_lt_iff_le.mpr strict.1⟩

/-- A true condition sends an `ite` to its first branch. -/
theorem ite_eval_of_true {context : Ctx} {ty : Ty}
    {condition : (context, 𝕀) ⊢ 𝔹}
    {left right : (context, 𝕀) ⊢ ty}
    (pure : Pure (Phrase.ite condition left right))
    (input : Env Semantics.base (.unitInterval :: context))
    (holds : condition.eval Semantics.base (Pure.left pure) input = true) :
    (Phrase.ite condition left right).eval Semantics.base pure input =
      left.eval Semantics.base (Pure.left (Pure.right pure)) input := by
  simp only [Phrase.eval]
  split
  · rfl
  · rename_i refused
    exact nomatch refused.symm.trans holds

/-- A false condition sends an `ite` to its second branch. -/
theorem ite_eval_of_false {context : Ctx} {ty : Ty}
    {condition : (context, 𝕀) ⊢ 𝔹}
    {left right : (context, 𝕀) ⊢ ty}
    (pure : Pure (Phrase.ite condition left right))
    (input : Env Semantics.base (.unitInterval :: context))
    (fails : condition.eval Semantics.base (Pure.left pure) input = false) :
    (Phrase.ite condition left right).eval Semantics.base pure input =
      right.eval Semantics.base (Pure.right (Pure.right pure)) input := by
  simp only [Phrase.eval]
  split
  · rename_i accepted
    exact nomatch accepted.symm.trans fails
  · rfl

/-- One decoder induction chooses a semantic table before reading any region.
Its result covers arbitrary intermediate types and retains every row weight. -/
@[trust_claim] theorem uniformValueTable?_represents {context : Ctx} {ty : Ty}
    (exact : Env base context) (semantic : (HigherOrder.environment context).Carrier)
    (inputs : InputsRelated context exact semantic) (value : (context, 𝕀) ⊢ ty)
    (interpretable : HigherOrder.Interpretable value)
    (lower upper : Term) (lowerNonnegative : Dedekind.le Dedekind.zero lower.denote)
    (atMostOne : Dedekind.le upper.denote Dedekind.one) {table : Table (ty.denote base)}
    (defined : uniformValueTable? value (uniformLeaf exact) lower upper = some table) :
    ∃ semanticTable, RowsRelated ty table semanticTable ∧
      ∀ region, (HigherOrder.space ty).toMeasurable.Measurable region →
        uniform01 (Set.inter (unitBand lower.denote upper.denote)
          fun sample => region (HigherOrder.interpret value interpretable (sample, semantic))) =
            semanticTable.toMeasure (HigherOrder.space ty).toMeasurable region := by
  rcases uniformValueTable?_shape value with ⟨condition, left, right, rfl⟩ | leaf
  · rw [uniformValueTable?_ite] at defined
    dsimp only [bind, Option.bind] at defined
    split at defined
    · cases defined
    rename_i empty emptyFound
    try dsimp only at defined
    cases empty
    case true =>
      try dsimp only at defined
      rw [ite_eq_left rfl] at defined
      cases defined
      exact ⟨0, .nil, fun region _ => empty_mass _ _ ((Term.le?_sound emptyFound).mp rfl) region⟩
    try dsimp only at defined
    rw [ite_eq_right Bool.false_ne_true] at defined
    have leftInterpretable : HigherOrder.Interpretable left := interpretable.2.1
    have rightInterpretable : HigherOrder.Interpretable right := interpretable.2.2
    cases found : headSplit? (uniformLeaf exact) condition with
    | none =>
        rw [found] at defined
        exact decoderLeaf_represents exact semantic inputs _ interpretable
          lower upper lowerNonnegative atMostOne defined
    | some split =>
    rw [found] at defined
    have splitReads := headSplit?_related exact semantic inputs (headSplit?_pure exact found) found
    have onTrue : ∀ region : Set (HigherOrder.space ty).Carrier, ∀ sample : UnitInterval,
        HigherOrder.interpret condition interpretable.1 (sample, semantic) = true →
          (region (HigherOrder.interpret (Phrase.ite condition left right) interpretable (sample, semantic)) ↔
            region (HigherOrder.interpret left leftInterpretable (sample, semantic))) := by
      intro region sample holds
      change region (match HigherOrder.interpret condition interpretable.1 (sample, semantic) with
        | true => HigherOrder.interpret left leftInterpretable (sample, semantic)
        | false => HigherOrder.interpret right rightInterpretable (sample, semantic)) ↔ _
      rw [holds]
    have onFalse : ∀ region : Set (HigherOrder.space ty).Carrier, ∀ sample : UnitInterval,
        HigherOrder.interpret condition interpretable.1 (sample, semantic) = false →
          (region (HigherOrder.interpret (Phrase.ite condition left right) interpretable (sample, semantic)) ↔
            region (HigherOrder.interpret right rightInterpretable (sample, semantic))) := by
      intro region sample fails
      change region (match HigherOrder.interpret condition interpretable.1 (sample, semantic) with
        | true => HigherOrder.interpret left leftInterpretable (sample, semantic)
        | false => HigherOrder.interpret right rightInterpretable (sample, semantic)) ↔ _
      rw [fails]
    cases split with
    | below threshold =>
        dsimp only at defined
        split at defined
        · cases defined
        rename_i smaller smallerFound
        try dsimp only at defined
        split at defined
        · cases defined
        rename_i below belowFound
        try dsimp only at defined
        split at defined
        · cases defined
        rename_i larger largerFound
        try dsimp only at defined
        split at defined
        · cases defined
        rename_i above aboveFound
        try dsimp only at defined
        cases defined
        have smallerSpec := min?_spec smallerFound
        have largerSpec := max?_spec largerFound
        obtain ⟨belowTable, belowRows, belowMass⟩ := uniformValueTable?_represents exact semantic inputs
          left leftInterpretable lower smaller lowerNonnegative
          (Dedekind.le_trans smallerSpec.2 atMostOne) belowFound
        obtain ⟨aboveTable, aboveRows, aboveMass⟩ := uniformValueTable?_represents exact semantic inputs
          right rightInterpretable larger upper
          (Dedekind.le_trans lowerNonnegative largerSpec.2) atMostOne aboveFound
        refine ⟨belowTable + aboveTable, belowRows.add aboveRows, ?_⟩
        intro region regionMeasurable
        rw [band_split_mass _ _ threshold.denote _ _ smallerSpec.1 largerSpec.1 _
            (fun sample => region (HigherOrder.interpret left leftInterpretable (sample, semantic)))
            (fun sample => region (HigherOrder.interpret right rightInterpretable (sample, semantic)))
            (fun sample below => onTrue region sample ((splitReads sample).mpr below))
            (fun sample above => onFalse region sample (Bool.eq_false_iff.mpr fun holds =>
              not_lt_iff_le.mpr above.1 ((splitReads sample).mp holds))),
          Table.toMeasure_add, Measure.add_apply_measurable _ _ @regionMeasurable,
          ← belowMass region @regionMeasurable, ← aboveMass region @regionMeasurable]
    | above threshold =>
        dsimp only at defined
        split at defined
        · cases defined
        rename_i smaller smallerFound
        try dsimp only at defined
        split at defined
        · cases defined
        rename_i below belowFound
        try dsimp only at defined
        split at defined
        · cases defined
        rename_i larger largerFound
        try dsimp only at defined
        split at defined
        · cases defined
        rename_i above aboveFound
        try dsimp only at defined
        cases defined
        have smallerSpec := min?_spec smallerFound
        have largerSpec := max?_spec largerFound
        obtain ⟨belowTable, belowRows, belowMass⟩ := uniformValueTable?_represents exact semantic inputs
          right rightInterpretable lower smaller lowerNonnegative
          (Dedekind.le_trans smallerSpec.2 atMostOne) belowFound
        obtain ⟨aboveTable, aboveRows, aboveMass⟩ := uniformValueTable?_represents exact semantic inputs
          left leftInterpretable larger upper
          (Dedekind.le_trans lowerNonnegative largerSpec.2) atMostOne aboveFound
        refine ⟨belowTable + aboveTable, belowRows.add aboveRows, ?_⟩
        intro region regionMeasurable
        rw [band_split_mass _ _ threshold.denote _ _ smallerSpec.1 largerSpec.1 _
            (fun sample => region (HigherOrder.interpret right rightInterpretable (sample, semantic)))
            (fun sample => region (HigherOrder.interpret left leftInterpretable (sample, semantic)))
            (fun sample below => onFalse region sample (Bool.eq_false_iff.mpr fun holds =>
              not_lt_iff_le.mpr below.1 ((splitReads sample).mp holds)))
            (fun sample above => onTrue region sample ((splitReads sample).mpr above)),
          Table.toMeasure_add, Measure.add_apply_measurable _ _ @regionMeasurable,
          ← belowMass region @regionMeasurable, ← aboveMass region @regionMeasurable]
    | constant holds =>
        cases holds with
        | true =>
            obtain ⟨semanticTable, rows, mass⟩ := uniformValueTable?_represents exact semantic inputs
              left leftInterpretable lower upper lowerNonnegative atMostOne defined
            refine ⟨semanticTable, rows, ?_⟩
            intro region regionMeasurable
            have same : Set.inter (unitBand lower.denote upper.denote)
                (fun sample => region (HigherOrder.interpret (Phrase.ite condition left right) interpretable
                  (sample, semantic))) =
                Set.inter (unitBand lower.denote upper.denote)
                (fun sample => region (HigherOrder.interpret left leftInterpretable (sample, semantic))) :=
              Set.ext fun sample => and_congr_right fun _ => onTrue region sample (splitReads sample)
            rw [same]
            exact mass region @regionMeasurable
        | false =>
            obtain ⟨semanticTable, rows, mass⟩ := uniformValueTable?_represents exact semantic inputs
              right rightInterpretable lower upper lowerNonnegative atMostOne defined
            refine ⟨semanticTable, rows, ?_⟩
            intro region regionMeasurable
            have same : Set.inter (unitBand lower.denote upper.denote)
                (fun sample => region (HigherOrder.interpret (Phrase.ite condition left right) interpretable
                  (sample, semantic))) =
                Set.inter (unitBand lower.denote upper.denote)
                (fun sample => region (HigherOrder.interpret right rightInterpretable (sample, semantic))) :=
              Set.ext fun sample => and_congr_right fun _ => onFalse region sample (splitReads sample)
            rw [same]
            exact mass region @regionMeasurable
  · rw [leaf] at defined
    exact decoderLeaf_represents exact semantic inputs value interpretable
      lower upper lowerNonnegative atMostOne defined
termination_by value

/-- The first-order mass equation is the reading of the general semantic table. -/
@[trust_claim] theorem uniformValueTable?_mass {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (exact : Env base context) (region : Set (ty.denote Semantics.base))
    (regionMeasurable : result.space.Measurable region) (value : (context, 𝕀) ⊢ ty) (pure : Pure value)
    (lower upper : Term) (lowerNonnegative : Dedekind.le Dedekind.zero lower.denote)
    (atMostOne : Dedekind.le upper.denote Dedekind.one) {table : Table (ty.denote base)}
    (defined : uniformValueTable? value (uniformLeaf exact) lower upper = some table) :
    uniform01 (Set.inter (unitBand lower.denote upper.denote)
      fun sample => region (value.eval Semantics.base pure (sample, embedEnv environment exact))) =
        embedTable result table region := by
  let semantic := HigherOrder.ofAtomicEnvironmentHom environment (embedEnv environment exact)
  obtain ⟨semanticTable, rows, mass⟩ := uniformValueTable?_represents exact semantic
    (InputsRelated.embed environment exact) value (HigherOrder.Interpretable.of_pure pure) lower upper
    lowerNonnegative atMostOne defined
  have environmentRelated := (HigherOrder.environmentsRelated_iff_toAtomicEnvironment environment
    semantic (embedEnv environment exact)).mpr (HigherOrder.toAtomicEnvironment_ofAtomicEnvironment _ _)
  have agrees : ∀ sample : UnitInterval, HigherOrder.toAtomic result
      (HigherOrder.interpret value (HigherOrder.Interpretable.of_pure pure) (sample, semantic)) =
        value.eval Semantics.base pure (sample, embedEnv environment exact) :=
    fun sample => (HigherOrder.related_iff_toAtomic result _ _).mp
      (HigherOrder.meaning_related value pure _ _ ⟨rfl, environmentRelated⟩)
  have measurable : (HigherOrder.space ty).toMeasurable.Measurable
      (Set.preimage (HigherOrder.toAtomic result) region) :=
    HigherOrder.toAtomic_measurable result regionMeasurable
  have equation := mass (Set.preimage (HigherOrder.toAtomic result) region) @measurable
  have read : semanticTable.toMeasure (HigherOrder.space ty).toMeasurable
      (Set.preimage (HigherOrder.toAtomic result) region) = embedTable result table region := by
    rw [← Measure.map_apply _ (HigherOrder.toAtomic result)
      (HigherOrder.toAtomic_measurable result) regionMeasurable,
      ← Table.toMeasure_map, rows.read result]
    rfl
  rw [read] at equation
  simpa only [Set.preimage, agrees] using equation

/-! ### The whole unit interval -/

/-- The unit interval and the band from zero to one differ by the single point
one, which the uniform law does not see. -/
theorem uniform01_band_whole (other : Set UnitInterval) :
    uniform01 other = uniform01 (Set.inter
      (unitBand (Dedekind.selection.ofRat 0) (Dedekind.selection.ofRat 1)) other) := by
  let one : UnitInterval := intervalLiteral ⟨1, Rat.le_refl⟩
  apply Measure.measure_eq_of_null_difference
  · apply Measure.NullSet.mono
      (show uniform01.NullSet (Set.singleton one) from uniform01_singleton one)
    intro sample member
    apply Subtype.ext
    apply Dedekind.le_antisymm
    · rw [show one.val = Dedekind.selection.ofRat 1 from rfl, Dedekind.ofRat_one]
      exact sample.property.2
    · apply not_lt_iff_le.mp
      intro below
      apply member.2
      refine ⟨⟨?_, below⟩, member.1⟩
      rw [Dedekind.ofRat_zero]
      exact sample.property.1
  · apply uniform01.null_empty.mono
    intro sample member
    exact member.2 member.1.2

/-- The returned value as a morphism of the draw, with the actual input held.
The value need only have a meaning: a branch the decoder never reads may be
unadmitted. -/
@[trust_claim] noncomputable def uniformReadHom {context : Ctx} {ty : Ty} (value : (context, 𝕀) ⊢ ty)
    (interpretable : HigherOrder.Interpretable value)
    (semantic : (HigherOrder.environment context).Carrier) :
    Problib.QuasiBorel.Hom (HigherOrder.space .unitInterval) (HigherOrder.space ty) :=
  Problib.QuasiBorel.Hom.comp (HigherOrder.interpret value interpretable)
    (Problib.QuasiBorel.Space.pair (Problib.QuasiBorel.Hom.identity _)
      (Problib.QuasiBorel.Hom.constant _ _ semantic))

/-- `uniformReadHom` at an admitted value. -/
@[trust_claim] noncomputable def uniformReturnHom {context : Ctx} {ty : Ty} (value : (context, 𝕀) ⊢ ty)
    (pure : Pure value) (semantic : (HigherOrder.environment context).Carrier) :
    Problib.QuasiBorel.Hom (HigherOrder.space .unitInterval) (HigherOrder.space ty) :=
  uniformReadHom value (HigherOrder.Interpretable.of_pure pure) semantic

private theorem uniformReturn_measurable {context : Ctx} {ty : Ty}
    (value : (context, 𝕀) ⊢ ty)
    (interpretable : HigherOrder.Interpretable value)
    (semantic : (HigherOrder.environment context).Carrier) :
    MeasurableMap unitBorel (HigherOrder.space ty).toMeasurable (uniformReadHom value interpretable semantic) := by
  have measured : MeasurableMap (HigherOrder.space .unitInterval).toMeasurable
      (HigherOrder.space ty).toMeasurable (uniformReadHom value interpretable semantic) :=
    (uniformReadHom value interpretable semantic).toMeasurable
  change MeasurableMap (Problib.QuasiBorel.Space.ofMeasurable
    Problib.Measure.Real.borel unitBorel).toMeasurable _ _ at measured
  have unitStandard : StandardBorel unitBorel := FirstOrder.unitInterval.standardBorel
  rw [Problib.QuasiBorel.Space.toMeasurable_of_standardBorel_real unitStandard] at measured
  exact @measured

/-- The returned Uniform law is the pushforward of the existing unit-interval law. -/
private theorem uniformReturn_val {context : Ctx} {ty : Ty}
    (value : (context, 𝕀) ⊢ ty)
    (interpretable : HigherOrder.Interpretable value)
    (semantic : (HigherOrder.environment context).Carrier) :
    (Problib.QuasiBorel.SFinite.ofProbability (Problib.QuasiBorel.Probability.map
      (uniformReadHom value interpretable semantic) HigherOrder.uniformLaw)).val =
      uniform01.map (uniformReadHom value interpretable semantic) (uniformReturn_measurable value interpretable semantic) := by
  rw [Problib.QuasiBorel.SFinite.ofProbability_val, Problib.QuasiBorel.Probability.map_val]
  have raw : HigherOrder.uniformLaw.val.val.map (fun point => point)
      (HigherOrder.read_measurable FirstOrder.unitInterval) = uniform01 :=
    HigherOrder.uniformLaw_toGiry
  rw [← raw]
  exact (Measure.map_comp HigherOrder.uniformLaw.val.val (fun point => point)
    (uniformReadHom value interpretable semantic) (HigherOrder.read_measurable FirstOrder.unitInterval)
    (uniformReturn_measurable value interpretable semantic)).symm

/-- Both Uniform return arms represent the law at arbitrary related inputs and
any meaning of the returned value. The Boolean literal fast path and the
decoder share this consequence. -/
@[trust_claim] theorem uniformBindTable?_represents {context : Ctx} {ty : Ty}
    (exact : Env base context) (semantic : (HigherOrder.environment context).Carrier)
    (inputs : InputsRelated context exact semantic) (value : (context, 𝕀) ⊢ ty)
    (interpretable : HigherOrder.Interpretable value)
    {table : Table (ty.denote base)}
    (defined : uniformBindTable? (Phrase.prim .uniform .argsNil : Code context .prob .unitInterval)
      (Code.ret value) exact = some table) :
    TableRepresents ty table (Problib.QuasiBorel.SFinite.ofProbability
      (Problib.QuasiBorel.Probability.map (uniformReadHom value interpretable semantic) HigherOrder.uniformLaw)) := by
  have decoded : uniformValueTable? value (uniformLeaf exact) (.rat 0) (.rat 1) = some table →
      TableRepresents ty table (Problib.QuasiBorel.SFinite.ofProbability
        (Problib.QuasiBorel.Probability.map (uniformReadHom value interpretable semantic) HigherOrder.uniformLaw)) := by
    intro found
    have zeroLe : Dedekind.le Dedekind.zero (Term.rat 0).denote := by
      rw [Term.denote_rat, Dedekind.ofRat_zero]; exact Dedekind.le_refl _
    have oneLe : Dedekind.le (Term.rat 1).denote Dedekind.one := by
      rw [Term.denote_rat, Dedekind.ofRat_one]; exact Dedekind.le_refl _
    obtain ⟨semanticTable, rows, mass⟩ := uniformValueTable?_represents exact semantic inputs value interpretable
      (.rat 0) (.rat 1) zeroLe oneLe found
    refine ⟨semanticTable, rows, ?_⟩
    rw [uniformReturn_val]
    apply Measure.ext
    intro region measurable
    rw [Measure.map_apply _ _ _ @measurable, uniform01_band_whole]
    exact mass region @measurable
  cases ty <;> try (exact decoded defined)
  cases value <;> try (exact decoded defined)
  rename_i compared threshold op
  cases op <;> try (exact decoded defined)
  cases compared <;> try (exact decoded defined)
  rename_i boundVar
  cases boundVar <;> try (exact decoded defined)
  cases threshold <;> try (exact decoded defined)
  rename_i literal
  cases defined
  refine ⟨Table.ofFinite (thresholdMeasure literal), RowsRelated.booleans _, ?_⟩
  rw [uniformReturn_val]
  apply Measure.ext
  intro region measurable
  rw [Measure.map_apply _ _ _ @measurable]
  change uniform01 (Set.preimage
    (fun sample => Semantics.base.intervalLt sample (Semantics.base.intervalLiteral literal)) region) = _
  have thresholdMass := congrArg (fun measure : Measure (Space.discrete Bool) => measure region)
    (uniform_threshold literal)
  have evaluated := Measure.map_apply uniform01
    (fun sample : UnitInterval =>
      Semantics.base.intervalLt sample (Semantics.base.intervalLiteral literal))
    (threshold_measurable literal) (Space.discrete_measurable region)
  rw [← Table.toMeasure_ofFinite (Space.discrete Bool) (thresholdMeasure literal)] at thresholdMass
  exact evaluated.symm.trans (thresholdMass.trans (Table.toMeasure_change_space _ _ _ region
    (Space.discrete_measurable region) @measurable))

/-- `uniformBindTable?_represents` at an admitted returned value. -/
@[trust_claim] theorem uniformBindTable?_law {context : Ctx} {ty : Ty}
    (exact : Env base context) (semantic : (HigherOrder.environment context).Carrier)
    (inputs : InputsRelated context exact semantic) (value : (context, 𝕀) ⊢ ty) (pure : Pure value)
    {table : Table (ty.denote base)}
    (defined : uniformBindTable? (Phrase.prim .uniform .argsNil : Code context .prob .unitInterval)
      (Code.ret value) exact = some table) :
    TableRepresents ty table (Problib.QuasiBorel.SFinite.ofProbability
      (Problib.QuasiBorel.Probability.map (uniformReturnHom value pure semantic) HigherOrder.uniformLaw)) :=
  uniformBindTable?_represents exact semantic inputs value (HigherOrder.Interpretable.of_pure pure) defined

/-- Wherever the evaluator answers a bind through the Uniform fragment, the
table represents the bind's law at every related input. -/
@[trust_claim] theorem uniformBind_represents {context : Ctx} {left right : Grade} {first ty : Ty}
    (source : Code context left first) (continuation : Code (first :: context) right ty)
    (interpretable : HigherOrder.Interpretable (Code.bind source continuation))
    (exact : Env base context) (semantic : (HigherOrder.environment context).Carrier)
    (inputs : InputsRelated context exact semantic) {table : Table (ty.denote base)}
    (defined : uniformBindTable? source continuation exact = some table) :
    TableRepresents ty table
      (HigherOrder.Laws.embed (Grade.join left right) (HigherOrder.space ty)
        (HigherOrder.interpret (Code.bind source continuation) interpretable semantic)) := by
  cases source <;> try (cases defined; done)
  rename_i primitive arguments
  cases primitive
  case categorical =>
    first | (cases defined; done) | simp [uniformBindTable?] at defined
  cases arguments
  cases continuation <;> try (cases defined; done)
  rename_i value
  have law : HigherOrder.Laws.embed .prob (HigherOrder.space ty)
      (HigherOrder.interpret (Code.bind (Phrase.prim .uniform .argsNil) (Code.ret value))
        interpretable semantic) =
      Problib.QuasiBorel.SFinite.ofProbability (Problib.QuasiBorel.Probability.map
        (uniformReadHom value interpretable.2 semantic) HigherOrder.uniformLaw) := by
    rw [HigherOrder.interpret_bind_apply]
    rfl
  have represented := uniformBindTable?_represents exact semantic inputs value interpretable.2 defined
  rw [← law] at represented
  exact represented

end RePPL.Ch.Finite
