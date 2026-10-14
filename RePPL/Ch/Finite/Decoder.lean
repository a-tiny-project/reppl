import RePPL.Ch.Finite.Sound.Uniform
import RePPL.Ch.Finite.Draw
import Trust.Claim

/-! # Decoder chains over term thresholds

A decoder chain reads one Uniform draw through an `ite` per threshold: the
draw below the first threshold gives the first value, below the second the
second, and so on, with the last value above every threshold. Each threshold
is a real the evaluator reads as a term, so a threshold may be any exact real,
not only a rational.

`chain_table` states what the evaluator's table of a chain is: one row per
value, in order, whose weight denotes the distance between consecutive
thresholds. It needs the thresholds to ascend strictly between the lower end
of the band and one, and then the evaluator decides every comparison it makes
or refuses, and its table is that one whenever it answers.
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite

open RePPL.Ch.Semantics
open Problib.Measure Problib.Measure.Real Problib.Real Problib.Real.Construction

/-- A table's rows match expected rows: the same values, in order, with
weights of the expected denotations. -/
def RowsMatch {α : Type} : List (α × NNTerm) → List (α × Carrier) → Prop
  | [], [] => True
  | row :: rows, expected :: rest =>
      row.1 = expected.1 ∧ row.2.val.denote = expected.2 ∧ RowsMatch rows rest
  | _, _ => False

@[trust_claim] theorem RowsMatch.append {α : Type} :
    {rows more : List (α × NNTerm)} → {expected rest : List (α × Carrier)} →
    RowsMatch rows expected → RowsMatch more rest →
      RowsMatch (rows ++ more) (expected ++ rest)
  | [], _, [], _, _, tail => tail
  | _ :: _, _, _ :: _, _, ⟨value, weight, head⟩, tail => ⟨value, weight, head.append tail⟩

/-- The draw compared below a threshold: `u · 1 < threshold`. -/
def belowCut {context : Ctx} (threshold : (context, 𝕀) ⊢ ℝ) : (context, 𝕀) ⊢ 𝔹 :=
  Val.realLt (Val.realMul (Val.intervalToReal (Val.var .head)) (Val.real 1)) threshold

/-- A chain of values cut at thresholds, ending in the value above every
threshold. -/
def chain {context : Ctx} {ty : Ty} :
    List (((context, 𝕀) ⊢ ty) × ((context, 𝕀) ⊢ ℝ)) → ((context, 𝕀) ⊢ ty) →
      ((context, 𝕀) ⊢ ty)
  | [], last => last
  | (value, threshold) :: rest, last => Val.ite (belowCut threshold) value (chain rest last)

/-- Whether a value is a decoder leaf rather than an `ite`. -/
def leafValue {context : Ctx} {ty : Ty} : (context ⊢ ty) → Bool
  | .ite _ _ _ => false
  | _ => true

/-- The evaluator reads a value that is not an `ite` as one leaf. -/
@[trust_claim] theorem uniformValueTable?_of_leafValue {context : Ctx} {ty : Ty} (value : context ⊢ ty)
    (leaf : leafValue value = true) : uniformValueTable? value = decoderLeaf value := by
  cases value <;> first | rfl | cases leaf

/-- A Uniform draw read through a chain of at least one cut is tabled by the
chain's decoder table over the unit interval. -/
@[trust_claim] theorem table?_chain {context : Ctx} {ty : Ty}
    (value : (context, 𝕀) ⊢ ty) (threshold : (context, 𝕀) ⊢ ℝ)
    (rest : List (((context, 𝕀) ⊢ ty) × ((context, 𝕀) ⊢ ℝ)))
    (last : (context, 𝕀) ⊢ ty)
    (environment : Env base context) :
    (table? (Code.bind Uniform (Code.ret (chain ((value, threshold) :: rest) last))) environment :
        Option _) =
      uniformValueTable? (chain ((value, threshold) :: rest) last) (uniformLeaf environment)
        (.rat 0) (.rat 1) := by
  rw [table?_bind_of_uniform _ _ _ rfl, chain]
  cases ty <;> rfl

/-- A Uniform draw read through a single value the reader accepts is tabled by
that value's decoder table: an accepted value does not read the draw, so it is
not the literal threshold test. -/
@[trust_claim] theorem table?_readLeaf {context : Ctx} {ty : Ty} (value : (context, 𝕀) ⊢ ty)
    (environment : Env base context) {output : ty.denote base}
    (reads : uniformLeaf environment value = some output) :
    (table? (Code.bind Uniform (Code.ret value)) environment : Option _) =
      uniformValueTable? value (uniformLeaf environment) (.rat 0) (.rat 1) := by
  rw [table?_bind_of_uniform _ _ _ rfl]
  cases ty <;> try rfl
  cases value <;> try rfl
  rename_i compared threshold op
  cases op <;> try rfl
  cases compared <;> try rfl
  rename_i boundVar
  cases boundVar <;> try rfl
  cases threshold <;> try rfl
  cases reads

/-- A Uniform draw read through a chain is tabled by the chain's decoder table
over the unit interval, where the reader accepts the chain's last value. -/
@[trust_claim] theorem table?_chainCode {context : Ctx} {ty : Ty}
    (steps : List (((context, 𝕀) ⊢ ty) × ((context, 𝕀) ⊢ ℝ)))
    (last : (context, 𝕀) ⊢ ty)
    (environment : Env base context) {output : ty.denote base}
    (reads : uniformLeaf environment last = some output) :
    (table? (Code.bind Uniform (Code.ret (chain steps last))) environment : Option _) =
      uniformValueTable? (chain steps last) (uniformLeaf environment) (.rat 0) (.rat 1) := by
  cases steps with
  | nil => exact table?_readLeaf last environment reads
  | cons step rest => exact table?_chain step.1 step.2 rest last environment

/-- One step of a chain, with what a reader makes of its value and threshold. -/
structure ChainStep {context : Ctx} {ty : Ty}
    (read : DrawFreeReader (.unitInterval :: context)) where
  value : (context, 𝕀) ⊢ ty
  threshold : (context, 𝕀) ⊢ ℝ
  output : ty.denote base
  cut : Term
  reads : read value = some output
  cuts : read threshold = some cut
  leaf : uniformValueTable? value = decoderLeaf value

/-- The rows a chain's table should have: each value with the distance from the
previous threshold to its own, and the last with the distance to one. -/
noncomputable def chainWidths {α : Type} (previous : Carrier) :
    List (α × Carrier) → α → List (α × Carrier)
  | [], last => [(last, Dedekind.sub Dedekind.one previous)]
  | (output, cut) :: rest, last => (output, Dedekind.sub cut previous) :: chainWidths cut rest last

/-- Thresholds that ascend strictly from `previous` and stay below one. -/
def Ascending (previous : Carrier) : List Carrier → Prop
  | [] => Dedekind.lt previous Dedekind.one
  | cut :: rest => Dedekind.lt previous cut ∧ Ascending cut rest

/-- A chain cut reads the draw below its threshold. -/
@[trust_claim] theorem headSplit?_belowCut {context : Ctx} (read : DrawFreeReader (.unitInterval :: context))
    (threshold : (context, 𝕀) ⊢ ℝ) :
    headSplit? read (belowCut threshold) =
      (do scaledSplit? (← read (Val.real 1 : (context, 𝕀) ⊢ ℝ)) (← read threshold)) :=
  rfl

private theorem one_denote : (Term.rat 1).denote = Dedekind.one := by
  rw [Term.denote_rat, Dedekind.ofRat_one]

/-- The smaller of two terms, where the second is at most the first, denotes
the second. -/
private theorem min?_denote {left right smaller : Term}
    (found : Term.min? left right = some smaller)
    (ordered : Dedekind.le right.denote left.denote) : smaller.denote = right.denote := by
  unfold Term.min? at found
  cases decided : Term.lt? left right with
  | none => rw [decided] at found; cases found
  | some less =>
    rw [decided] at found
    cases found
    cases less
    · rfl
    · exact absurd (Dedekind.lt_of_lt_of_le ((Term.lt?_sound _ _ true decided).mp rfl) ordered)
        (Dedekind.lt_irrefl _)

/-- The larger of two terms, where the first is at most the second, denotes
the second. -/
private theorem max?_denote {left right larger : Term}
    (found : Term.max? left right = some larger)
    (ordered : Dedekind.le left.denote right.denote) : larger.denote = right.denote := by
  unfold Term.max? at found
  cases decided : Term.lt? left right with
  | none => rw [decided] at found; cases found
  | some less =>
    rw [decided] at found
    cases found
    cases less
    · have reversed : Dedekind.le right.denote left.denote :=
        not_lt_iff_le.mp fun strict =>
          Bool.false_ne_true ((Term.lt?_sound _ _ false decided).mpr strict)
      exact Dedekind.le_antisymm ordered reversed
    · rfl

/-- A leaf over a nonempty band is one row of the band's width. -/
private theorem decoderLeaf_row {context : Ctx} {ty : Ty}
    {read : DrawFreeReader (.unitInterval :: context)}
    {value : (context, 𝕀) ⊢ ty} {output : ty.denote base} (reads : read value = some output)
    {lower upper : Term} (nonempty : Dedekind.lt lower.denote upper.denote)
    {table : Table (ty.denote base)}
    (defined : decoderLeaf value read lower upper = some table) :
    RowsMatch table.weights [(output, Dedekind.sub upper.denote lower.denote)] := by
  simp only [decoderLeaf] at defined
  split at defined
  · rename_i emptyFound
    exact absurd (Dedekind.lt_of_lt_of_le nonempty ((Term.le?_sound emptyFound).mp rfl))
      (Dedekind.lt_irrefl _)
  · rename_i emptyFound
    rw [reads] at defined
    cases defined
    exact ⟨rfl, Term.denote_difference upper lower, trivial⟩
  · cases defined

/-- The evaluator's table of a chain over the band from `lower` to one, where
the thresholds ascend strictly: one row per value, in order, each weighing the
distance between consecutive thresholds. -/
@[trust_claim] theorem chain_table {context : Ctx} {ty : Ty} (read : DrawFreeReader (.unitInterval :: context))
    (unit : read (Val.real 1 : (context, 𝕀) ⊢ ℝ) = some (.rat 1))
    (steps : List (ChainStep (ty := ty) read)) (last : (context, 𝕀) ⊢ ty)
    (lastOutput : ty.denote base) (lastReads : read last = some lastOutput)
    (lastLeaf : uniformValueTable? last = decoderLeaf last)
    (lower : Term) (ascending : Ascending lower.denote (steps.map (·.cut.denote)))
    {table : Table (ty.denote base)}
    (defined : uniformValueTable? (chain (steps.map fun step => (step.value, step.threshold)) last)
      read lower (.rat 1) = some table) :
    RowsMatch table.weights
      (chainWidths lower.denote (steps.map fun step => (step.output, step.cut.denote))
        lastOutput) := by
  induction steps generalizing lower table with
  | nil =>
    rw [List.map_nil, chain, lastLeaf] at defined
    have nonempty : Dedekind.lt lower.denote (Term.rat 1).denote := one_denote ▸ ascending
    have rows := decoderLeaf_row lastReads nonempty defined
    rwa [one_denote] at rows
  | cons step rest induction =>
    obtain ⟨below, ascendingRest⟩ := ascending
    have belowOne : Dedekind.lt step.cut.denote Dedekind.one := by
      clear induction defined below
      induction rest generalizing step with
      | nil => exact ascendingRest
      | cons next more inner =>
        exact Dedekind.lt_trans ascendingRest.1 (inner next ascendingRest.2)
    have lowerOne : Dedekind.lt lower.denote Dedekind.one := Dedekind.lt_trans below belowOne
    rw [List.map_cons, chain, uniformValueTable?_ite] at defined
    dsimp only at defined
    have notEmpty : Term.le? (.rat 1) lower = some false := by
      cases decided : Term.le? (.rat 1) lower with
      | none => rw [decided] at defined; cases defined
      | some answer =>
        cases answer
        · rfl
        · have ordered := (Term.le?_sound decided).mp rfl
          rw [one_denote] at ordered
          exact absurd (Dedekind.lt_of_lt_of_le lowerOne ordered) (Dedekind.lt_irrefl _)
    have split : headSplit? read (belowCut step.threshold) =
        some (.below (Term.quotient step.cut (.rat 1))) := by
      rw [headSplit?_belowCut, unit, step.cuts]
      rfl
    have cutDenote : (Term.quotient step.cut (.rat 1)).denote = step.cut.denote := by
      rw [Term.denote_quotient, one_denote, Dedekind.div_one]
    simp only [notEmpty, split] at defined
    cases smallerFound : Term.min? (.rat 1) (Term.quotient step.cut (.rat 1)) with
    | none => simp only [smallerFound, bind, Option.bind] at defined; cases defined
    | some smaller =>
    have smallerDenote : smaller.denote = step.cut.denote :=
      (min?_denote smallerFound
        (by rw [cutDenote, one_denote]; exact Dedekind.le_of_lt belowOne)).trans cutDenote
    cases leafFound : uniformValueTable? step.value read lower smaller with
    | none => simp only [smallerFound, leafFound, bind, Option.bind] at defined; cases defined
    | some leafTable =>
    cases largerFound : Term.max? lower (Term.quotient step.cut (.rat 1)) with
    | none =>
      simp only [smallerFound, leafFound, largerFound, bind, Option.bind] at defined
      cases defined
    | some larger =>
    have largerDenote : larger.denote = step.cut.denote :=
      (max?_denote largerFound (by rw [cutDenote]; exact Dedekind.le_of_lt below)).trans cutDenote
    cases restFound : uniformValueTable?
        (chain (rest.map fun step => (step.value, step.threshold)) last) read larger (.rat 1) with
    | none =>
      simp only [smallerFound, leafFound, largerFound, restFound, bind, Option.bind] at defined
      cases defined
    | some restTable =>
    simp only [smallerFound, leafFound, largerFound, restFound, bind, Option.bind, pure,
      Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at defined
    subst defined
    rw [step.leaf] at leafFound
    have leafRows := decoderLeaf_row step.reads (smallerDenote ▸ below) leafFound
    rw [smallerDenote] at leafRows
    have restRows := induction larger (largerDenote ▸ ascendingRest) restFound
    rw [largerDenote] at restRows
    have rows := leafRows.append restRows
    simpa only [List.map_cons, chainWidths, List.cons_append, List.nil_append] using
      (show RowsMatch (leafTable + restTable).weights _ from rows)

/-! ### The value a chain gives a draw -/

/-- The output a chain gives a draw `sample`: that of the first step whose cut
lies above the draw, or the last output when no cut does. -/
noncomputable def pick {context : Ctx} {ty : Ty} {read : DrawFreeReader (.unitInterval :: context)}
    (sample : Carrier) : List (ChainStep (ty := ty) read) → ty.denote base → ty.denote base
  | [], last => last
  | step :: rest, last =>
      @ite _ (Dedekind.lt sample step.cut.denote) (Classical.propDecidable _) step.output
        (pick sample rest last)

/-- A cut's comparison holds exactly when the draw lies below the cut's real. -/
@[trust_claim] theorem belowCut_eval {context : Ctx} (environment : FirstOrderContext context)
    (exact : Env base context) {threshold : (context, 𝕀) ⊢ ℝ} {cut : Term}
    (cuts : uniformLeaf exact threshold = some cut) (pure : Pure (belowCut threshold))
    (sample : UnitInterval) :
    (belowCut threshold).eval Semantics.base pure (sample, embedEnv environment exact) = true ↔
      Dedekind.lt sample.val cut.denote := by
  have read := uniformLeaf_eval environment FirstOrder.real exact (Pure.right pure) cuts sample
  revert pure read
  unfold belowCut
  intro pure read
  show Problib.Measure.boolIndicator
      (fun value => Dedekind.lt value
        (threshold.eval Semantics.base (Pure.right pure) (sample, embedEnv environment exact)))
      (Dedekind.mul sample.val (Dedekind.selection.ofRat 1)) = true ↔ _
  rw [read, Dedekind.ofRat_one, Dedekind.mul_one]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- A chain evaluates at a draw to the output `pick` chooses for it. -/
@[trust_claim] theorem chain_eval {context : Ctx} {ty : Ty} (environment : FirstOrderContext context)
    (result : FirstOrder ty) (exact : Env base context) :
    (steps : List (ChainStep (ty := ty) (uniformLeaf exact))) →
    (last : (context, 𝕀) ⊢ ty) → {lastOutput : ty.denote base} →
    uniformLeaf exact last = some lastOutput →
    (pure : Pure (chain (steps.map fun step => (step.value, step.threshold)) last)) →
    (sample : UnitInterval) →
    (chain (steps.map fun step => (step.value, step.threshold)) last).eval Semantics.base pure
        (sample, embedEnv environment exact) =
      embed result (pick sample.val steps lastOutput)
  | [], last, _, lastReads, pure, sample =>
      uniformLeaf_eval environment result exact pure lastReads sample
  | step :: rest, last, lastOutput, lastReads, pure, sample => by
      by_cases below : Dedekind.lt sample.val step.cut.denote
      · have holds := (belowCut_eval environment exact step.cuts (Pure.left pure) sample).mpr below
        refine (ite_eval_of_true (condition := belowCut step.threshold) (left := step.value)
          (right := chain (rest.map fun link : ChainStep (ty := ty) (uniformLeaf exact) =>
            (link.value, link.threshold)) last)
          pure _ holds).trans ?_
        rw [show pick sample.val (step :: rest) lastOutput = step.output from
          ite_eq_left below]
        exact uniformLeaf_eval environment result exact _ step.reads sample
      · have fails : (belowCut step.threshold).eval Semantics.base (Pure.left pure)
            (sample, embedEnv environment exact) = false :=
          Bool.eq_false_iff.mpr fun holds =>
            below ((belowCut_eval environment exact step.cuts (Pure.left pure) sample).mp holds)
        refine (ite_eval_of_false (condition := belowCut step.threshold) (left := step.value)
          (right := chain (rest.map fun link : ChainStep (ty := ty) (uniformLeaf exact) =>
            (link.value, link.threshold)) last)
          pure _ fails).trans ?_
        rw [show pick sample.val (step :: rest) lastOutput = pick sample.val rest lastOutput from
          ite_eq_right below]
        exact chain_eval environment result exact rest last lastReads _ sample

/-! ### Drawing through a chain -/

/-- Draw through a chain's cuts with the draw read by `prefixes`: the first cut
the draw lies below gives its step's output, and the last output answers
above every cut. A comparison undecided within `fuel` precisions refuses. -/
def drawSteps {context : Ctx} {ty : Ty} {read : DrawFreeReader (.unitInterval :: context)}
    (prefixes : Nat → Int) (fuel : Nat) :
    List (ChainStep (ty := ty) read) → ty.denote base → Option (ty.denote base)
  | [], last => some last
  | step :: rest, last =>
      match Term.drawBelow step.cut prefixes fuel with
      | some true => some step.output
      | some false => drawSteps prefixes fuel rest last
      | none => none

/-- A draw that answers gives the output `pick` chooses for the draw's real. -/
@[trust_claim] theorem drawSteps_sound {context : Ctx} {ty : Ty} {read : DrawFreeReader (.unitInterval :: context)}
    {prefixes : Nat → Int} {sample : Carrier} (reads : Term.Reads sample prefixes) (fuel : Nat) :
    (steps : List (ChainStep (ty := ty) read)) → (last : ty.denote base) →
    {output : ty.denote base} → drawSteps prefixes fuel steps last = some output →
    output = pick sample steps last
  | [], _, _, drawn => (Option.some.inj drawn).symm
  | step :: rest, last, output, drawn => by
      unfold drawSteps at drawn
      split at drawn
      · rename_i below
        cases drawn
        exact (ite_eq_left ((Term.drawBelow_sound reads below).mp rfl)).symm
      · rename_i above
        rw [drawSteps_sound reads fuel rest last drawn]
        exact (ite_eq_right fun strict =>
          Bool.false_ne_true ((Term.drawBelow_sound reads above).mpr strict)).symm
      · cases drawn

/-- More fuel keeps a chain's answer. -/
@[trust_claim] theorem drawSteps_more {context : Ctx} {ty : Ty} {read : DrawFreeReader (.unitInterval :: context)}
    {prefixes : Nat → Int} {fuel more : Nat} (enough : fuel ≤ more) :
    (steps : List (ChainStep (ty := ty) read)) → (last : ty.denote base) →
    {output : ty.denote base} → drawSteps prefixes fuel steps last = some output →
    drawSteps prefixes more steps last = some output
  | [], _, _, drawn => drawn
  | step :: rest, last, output, drawn => by
      unfold drawSteps at drawn ⊢
      cases decided : Term.drawBelow step.cut prefixes fuel with
      | none => rw [decided] at drawn; cases drawn
      | some below =>
          rw [Term.drawBelow_more decided enough]
          rw [decided] at drawn
          cases below with
          | true => exact drawn
          | false => exact drawSteps_more enough rest last drawn

/-- A draw at none of a chain's regular cuts is decided within some fuel, and
gives the output `pick` chooses. -/
@[trust_claim] theorem drawSteps_answers {context : Ctx} {ty : Ty}
    {read : DrawFreeReader (.unitInterval :: context)} {prefixes : Nat → Int} {sample : Carrier}
    (reads : Term.Reads sample prefixes) :
    (steps : List (ChainStep (ty := ty) read)) → (last : ty.denote base) →
    (∀ step ∈ steps, Term.Regular step.cut) →
    (∀ step ∈ steps, sample ≠ step.cut.denote) →
    ∃ fuel, drawSteps prefixes fuel steps last = some (pick sample steps last)
  | [], last, _, _ => ⟨0, rfl⟩
  | step :: rest, last, regular, apart => by
      obtain ⟨first, below, decided⟩ := Term.drawBelow_answers (regular step (.head _)) reads
        (apart step (.head _))
      obtain ⟨second, drawn⟩ := drawSteps_answers reads rest last
        (fun other member => regular other (.tail _ member))
        (fun other member => apart other (.tail _ member))
      have answers : drawSteps prefixes (max first second) (step :: rest) last ≠ none := by
        unfold drawSteps
        rw [Term.drawBelow_more decided (Nat.le_max_left _ _)]
        cases below with
        | true => exact Option.some_ne_none _
        | false =>
            rw [drawSteps_more (Nat.le_max_right _ _) rest last drawn]
            exact Option.some_ne_none _
      obtain ⟨output, found⟩ := Option.ne_none_iff_exists'.mp answers
      exact ⟨max first second, found.trans
        (congrArg some (drawSteps_sound reads _ (step :: rest) last found))⟩

end RePPL.Ch.Finite
