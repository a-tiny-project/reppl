module

public import RePPL.Inference.Exact.RuntimeTable
public import RePPL.Ch.Exact.Term.Decoder
public import RePPL.Ch.Exact.Table

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Tables.RuntimeDecoder

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax Ch.Carrier.Space Ch.Exact.Term Ch.Exact Inference.Exact.Plan Inference.Exact.Encoded _root_.Probability Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction Probability.Inference

def steps {ι α : Type} (share : ι → NNTerm) (output : ι → α) : NNTerm → List ι → List (α × Term)
  | _, [] => []
  | _, [_] => []
  | offset, lane :: next :: rest =>
      let cumulative := NNTerm.add offset (share lane)
      (output lane, cumulative.val) :: steps share output cumulative (next :: rest)

def last {ι : Type} : List ι → ι → ι
  | [], fallback => fallback
  | [lane], _ => lane
  | _ :: next :: rest, fallback => last (next :: rest) fallback

theorem pick_steps {ι α : Type} (share : ι → NNTerm) (output : ι → α) (point : Carrier) :
    (offset : NNTerm) →
      (lanes : List ι) →
      (fallback : ι) →
      Decoder.pick point (steps share output offset lanes) (output (last lanes fallback)) =
        output (pickLane (fun lane => (share lane).denote) NNReal.toReal point offset.denote lanes
          fallback)
  | _, [], _ => rfl
  | _, [_], _ => rfl
  | offset, lane :: next :: rest, fallback => by
      classical
      simp only [steps, Decoder.pick, pickLane, last]
      rw [show (NNTerm.add offset (share lane)).val.denote =
        NNReal.toReal (NNReal.add offset.denote (share lane).denote) from
          congrArg NNReal.toReal (NNTerm.denote_add offset (share lane))]
      split
      · rfl
      · simpa only [NNTerm.denote_add] using
          pick_steps share output point (NNTerm.add offset (share lane)) (next :: rest) fallback

theorem regular_sum {left right : Expression} (first : left.Regular) (second : right.Regular) :
    (Expression.sum left right).Regular := by
  cases left <;> cases right <;> simp_all [Expression.sum, apply_ite, Expression.Regular]

theorem steps_regular {ι α : Type} (share : ι → NNTerm) (output : ι → α)
    (regular : ∀ lane, (share lane).val.expression.Regular) :
    (offset : NNTerm) →
      offset.val.expression.Regular →
      (lanes : List ι) →
      ∀ step ∈ steps share output offset lanes, step.2.expression.Regular
  | _, _, [], _, member => nomatch member
  | _, _, [_], _, member => nomatch member
  | offset, initial, lane :: next :: rest, step, member => by
      have cumulative : (NNTerm.add offset (share lane)).val.expression.Regular :=
        regular_sum initial (regular lane)
      rcases List.mem_cons.mp member with first | later
      · cases first
        exact cumulative
      · exact steps_regular share output regular _ cumulative (next :: rest) step later

structure Shares where
  count : Nat
  term : Fin count → NNTerm
  regular : ∀ lane, (term lane).val.expression.Regular

def Shares.Realizes (shares : Shares) (weights : List NNReal) : Prop :=
  weights.length = shares.count ∧
    ∀ lane,
      (shares.term lane).denote =
        NNReal.div (Distributions.Categorical.Runtime.Code.readAt weights lane.val)
          (Distributions.Categorical.Runtime.Law.readTotalValue
            (Distributions.Categorical.Runtime.Law.signValue weights) weights)

namespace Shares

def cuts (shares : Shares) : List (Nat × Term) :=
  steps shares.term Fin.val NNTerm.zero (List.finRange shares.count)

theorem last_finRange (count : Nat) (positive : 0 < count) (fallback : Fin count) :
    (last (List.finRange count) fallback).val = count - 1 := by
  have helper : ∀ (lanes : List (Fin count)) (fallback : Fin count) (nonempty : lanes ≠ []),
      last lanes fallback = lanes.getLast nonempty := by
    intro lanes fallback nonempty
    induction lanes with
    | nil => exact absurd rfl nonempty
    | cons lane rest previous =>
        cases rest with
        | nil => rfl
        | cons next rest => exact previous (List.cons_ne_nil _ _)
  have nonempty : List.finRange count ≠ [] := List.ne_nil_of_length_pos (by simpa using positive)
  rw [helper _ fallback nonempty]
  rw [List.getLast_eq_getElem]
  simp

theorem pick_eq_decodeValue {weights : List NNReal} (shares : Shares)
    (realizes : shares.Realizes weights) (point : UnitInterval) :
    Decoder.pick point.val shares.cuts (weights.length - 1) =
      Distributions.Categorical.Runtime.Law.decodeValue weights point := by
  obtain ⟨same, denotes⟩ := realizes
  cases shares with
  | mk count term regular =>
      cases same
      let shares : Shares := ⟨weights.length, term, regular⟩
      change Decoder.pick point.val shares.cuts _ = _
      cases weights with
      | nil => rfl
      | cons weight rest =>
          haveI : NeZero (weight :: rest).length := ⟨by simp⟩
          let fallback := Distributions.Categorical.Runtime.Law.lastLane (weight :: rest)
          have picked := pick_steps shares.term Fin.val point.val NNTerm.zero
            (List.finRange (weight :: rest).length) fallback
          rw [last_finRange (weight :: rest).length (Nat.zero_lt_succ _) fallback,
            NNTerm.denote_zero] at picked
          refine picked.trans ?_
          rw [Distributions.Categorical.Runtime.Law.decodeValue_eq]
          unfold categoricalIndex laneShare
          congr 2
          funext lane
          exact (denotes lane).trans
            (by rw [Distributions.Categorical.Runtime.Law.draws_total]; rfl)
end Shares

def readTerm (positive : Bool) (weight : NNTerm) : NNTerm :=
  bif positive then weight else NNTerm.one

def sumTerms : List NNTerm → NNTerm
  | [] => NNTerm.zero
  | term :: rest => NNTerm.add term (sumTerms rest)

theorem sumTerms_denote (terms : List NNTerm) :
    (sumTerms terms).denote = NNReal.additiveLaws.listSum (terms.map NNTerm.denote) := by
  induction terms with
  | nil => exact NNTerm.denote_zero
  | cons term rest previous =>
      exact (NNTerm.denote_add _ _).trans (congrArg (NNReal.add term.denote) previous)

theorem sumTerms_regular (terms : List NNTerm)
    (regular : ∀ term ∈ terms, term.val.expression.Regular) :
    (sumTerms terms).val.expression.Regular := by
  induction terms with
  | nil => trivial
  | cons term rest previous =>
      exact regular_sum (regular term (.head _))
        (previous fun other member => regular other (.tail _ member))

theorem readTerm_denote (positive : Bool) (weight : NNTerm) :
    (readTerm positive weight).denote =
      Distributions.Categorical.Runtime.Law.readWith positive weight.denote := by
  cases positive
  · exact NNTerm.denote_one.trans NNReal.ofRat_one.symm
  · rfl

theorem readTerm_regular (positive : Bool) (weight : NNTerm)
    (regular : weight.val.expression.Regular) :
    (readTerm positive weight).val.expression.Regular := by
  cases positive
  · trivial
  · exact regular

theorem effective_denote (terms : List NNTerm) (positive : Bool) :
    (sumTerms (terms.map (readTerm positive))).denote =
      Distributions.Categorical.Runtime.Law.readTotalValue positive (terms.map NNTerm.denote) := by
  rw [sumTerms_denote, Distributions.Categorical.Runtime.Law.readTotalValue_eq, List.map_map,
    List.map_map]
  exact congrArg NNReal.additiveLaws.listSum
    (List.map_congr_left fun term _ => readTerm_denote positive term)

theorem regular_quotient {left right : Expression} (first : left.Regular) (second : right.Regular)
    (nonzero : right.denote ≠ Dedekind.zero) : (Expression.quotient left right).Regular := by
  cases left <;> cases right <;> simp_all [Expression.quotient, apply_ite, Expression.Regular]

def Shares.ofTerms (terms : List NNTerm) (nonempty : terms ≠ [])
    (regular : ∀ term ∈ terms, term.val.expression.Regular) (positive : Bool)
    (sign : Distributions.Categorical.Runtime.Law.signValue (terms.map NNTerm.denote) = positive) :
    Shares := by
  let total := sumTerms (terms.map (readTerm positive))
  have total_eq := effective_denote terms positive
  have total_positive : Dedekind.lt Dedekind.zero total.val.denote := by
    change NNReal.lt NNReal.zero total.denote
    apply (NNReal.zero_lt_iff_ne_zero _).mpr
    rw [total_eq, ← sign]
    exact Distributions.Categorical.Runtime.Law.readTotalValue_ne_zero
      (fun empty => nonempty (List.map_eq_nil_iff.mp empty))
  let divisor : PosTerm := ⟨total.val, total_positive⟩
  have total_regular : total.val.expression.Regular := by
    apply sumTerms_regular
    intro term member
    obtain ⟨raw, inside, rfl⟩ := List.mem_map.mp member
    exact readTerm_regular positive raw (regular raw inside)
  let raw (lane : Fin terms.length) : NNTerm := terms.get lane
  have total_nonzero : total.val.expression.denote ≠ Dedekind.zero := by
    intro zero
    change total.val.denote = Dedekind.zero at zero
    rw [zero] at total_positive
    exact Dedekind.lt_irrefl _ total_positive
  refine ⟨terms.length, (fun lane => NNTerm.div (readTerm positive (raw lane)) divisor), ?_⟩
  intro lane
  exact regular_quotient (readTerm_regular positive (raw lane) (regular _ (List.get_mem _ _)))
    total_regular total_nonzero

theorem Shares.ofTerms_realizes (terms : List NNTerm) (nonempty : terms ≠ [])
    (regular : ∀ term ∈ terms, term.val.expression.Regular) (positive : Bool)
    (sign : Distributions.Categorical.Runtime.Law.signValue (terms.map NNTerm.denote) = positive) :
    (Shares.ofTerms terms nonempty regular positive sign).Realizes (terms.map NNTerm.denote) := by
  refine ⟨List.length_map NNTerm.denote, ?_⟩
  intro lane
  change Fin terms.length at lane
  change (NNTerm.div (readTerm positive (terms.get lane)) _).denote = _
  rw [NNTerm.denote_div]
  change NNReal.div (readTerm positive (terms.get lane)).denote
    (sumTerms (terms.map (readTerm positive))).denote = _
  rw [readTerm_denote, effective_denote]
  have raw_eq : (terms.get lane).denote = (terms.map NNTerm.denote).get ⟨lane.val, by simp⟩ := by
    simp
  simp only [raw_eq, ← sign, Distributions.Categorical.Runtime.Law.readWith_signValue]

theorem Shares.law {β : Type} {rows : List (β × NNReal)} (shares : Shares)
    (realizes : shares.Realizes (rows.map Prod.snd)) (space : Space β) (fallback : β)
    (region : Set β) (measurable : space.Measurable region) :
    uniform01 (fun point =>
        region (Inference.Exact.RuntimeTable.decode rows fallback
          (Decoder.pick point.val shares.cuts ((rows.map Prod.snd).length - 1)))) =
      ((Distributions.Categorical.Runtime.Code.law (rows.map Prod.snd)).map
          (Inference.Exact.RuntimeTable.decode rows fallback) (MeasurableMap.from_discrete space _))
        region := by
  have ideal :=
    Distributions.Categorical.Runtime.Law.map_decode (rows.map Prod.snd)
      (Distributions.Categorical.Runtime.Law.decodeValue_measurable _)
  rw [← ideal, Measure.map_apply _ _ _ measurable,
    Measure.map_apply _ _ _ ((MeasurableMap.from_discrete space _) measurable)]
  apply congrArg uniform01
  funext point
  exact congrArg (fun position => region (Inference.Exact.RuntimeTable.decode rows fallback position))
    (shares.pick_eq_decodeValue realizes point)

theorem sign_of_decided {terms : List NNTerm} {positive : Bool}
    (decided : (sumTerms terms).positive? = some positive) :
    Distributions.Categorical.Runtime.Law.signValue (terms.map NNTerm.denote) = positive := by
  have same : (sumTerms terms).denote =
      Distributions.Categorical.Runtime.Code.total (terms.map NNTerm.denote) :=
    sumTerms_denote terms
  have sound := NNTerm.positive?_sound decided
  cases positive with
  | false =>
      apply Distributions.Categorical.Runtime.Law.signValue_zero
      by_cases zero : Distributions.Categorical.Runtime.Code.total (terms.map NNTerm.denote) = NNReal.zero
      · exact zero
      · have above := (NNReal.zero_lt_iff_ne_zero _).mpr zero
        rw [← same] at above
        exact False.elim (Bool.false_ne_true (sound.mpr above))
  | true =>
      apply Distributions.Categorical.Runtime.Law.signValue_positive
      intro zero
      have above := sound.mp rfl
      change NNReal.lt NNReal.zero (sumTerms terms).denote at above
      rw [same, zero] at above
      exact Dedekind.lt_irrefl _ above

def Shares.checked (terms : List NNTerm) (regular : ∀ term ∈ terms, term.val.expression.Regular)
    (positive : Bool) (decided : (sumTerms terms).positive? = some positive) : Shares := by
  cases terms with
  | nil => exact ⟨0, Fin.elim0, (fun lane => lane.elim0)⟩
  | cons term rest =>
      exact Shares.ofTerms (term :: rest) (List.cons_ne_nil _ _) regular positive
        (sign_of_decided decided)

theorem Shares.checked_realizes (terms : List NNTerm)
    (regular : ∀ term ∈ terms, term.val.expression.Regular) (positive : Bool)
    (decided : (sumTerms terms).positive? = some positive) :
    (Shares.checked terms regular positive decided).Realizes (terms.map NNTerm.denote) := by
  cases terms with
  | nil => exact ⟨rfl, fun lane => lane.elim0⟩
  | cons term rest =>
      exact Shares.ofTerms_realizes (term :: rest) (List.cons_ne_nil _ _) regular positive
        (sign_of_decided decided)

structure CheckedRows (β : Type) where
  table : Table β
  regular : ∀ row ∈ table.weights, row.2.val.expression.Regular
  positive : Bool
  decided : (sumTerms (table.weights.map Prod.snd)).positive? = some positive

namespace CheckedRows

def build? {β : Type} (table : Table β)
    (regular : ∀ row ∈ table.weights, row.2.val.expression.Regular) : Option (CheckedRows β) :=
  match decided : (sumTerms (table.weights.map Prod.snd)).positive? with
  | none => none
  | some positive => some ⟨table, regular, positive, decided⟩

noncomputable def rows {β : Type} (checked : CheckedRows β) : List (β × NNReal) :=
  checked.table.weights.map fun row => (row.1, row.2.denote)

def shares {β : Type} (checked : CheckedRows β) : Shares :=
  Shares.checked (checked.table.weights.map Prod.snd) (fun term member => by
      obtain ⟨row, inside, rfl⟩ := List.mem_map.mp member
      exact checked.regular row inside) checked.positive checked.decided

theorem shares_realizes {β : Type} (checked : CheckedRows β) :
    checked.shares.Realizes (checked.rows.map Prod.snd) := by
  have same : (checked.table.weights.map Prod.snd).map NNTerm.denote =
      checked.rows.map Prod.snd := by simp only [rows, List.map_map, Function.comp_def]
  rw [← same]
  exact Shares.checked_realizes _ _ _ _

def draw {β : Type} (checked : CheckedRows β) (fallback : β) (prefixes : Nat → Int) (fuel : Nat) :
    Option β :=
  (Decoder.draw prefixes fuel checked.shares.cuts (checked.shares.count - 1)).map
    (fun position => (checked.table.weights.map Prod.fst).getD position fallback)

theorem decode_eq {β : Type} (checked : CheckedRows β) (fallback : β) (position : Nat) :
    (checked.table.weights.map Prod.fst).getD position fallback =
      Inference.Exact.RuntimeTable.decode checked.rows fallback position := by
  simp only [Inference.Exact.RuntimeTable.decode, rows, List.map_map, Function.comp_def]

theorem pick_eq {β : Type} (checked : CheckedRows β) (fallback : β) (point : UnitInterval) :
    Inference.Exact.RuntimeTable.decode checked.rows fallback
        (Decoder.pick point.val checked.shares.cuts (checked.shares.count - 1)) =
      Inference.Exact.RuntimeTable.decode checked.rows fallback
        (Distributions.Categorical.Runtime.Law.decodeValue (checked.rows.map Prod.snd) point) := by
  rw [← checked.shares_realizes.1, checked.shares.pick_eq_decodeValue checked.shares_realizes]

theorem cuts_regular {β : Type} (checked : CheckedRows β) :
    ∀ step ∈ checked.shares.cuts, step.2.expression.Regular :=
  steps_regular checked.shares.term Fin.val checked.shares.regular NNTerm.zero trivial _

end CheckedRows

namespace CheckedRows

noncomputable def ideal {β : Type} (checked : CheckedRows β) (fallback : β) (point : UnitInterval) :
    β :=
  Inference.Exact.RuntimeTable.decode checked.rows fallback
    (Distributions.Categorical.Runtime.Law.decodeValue (checked.rows.map Prod.snd) point)

structure Guarantees {β : Type} (checked : CheckedRows β) (space : Space β)
    (fallback : β) (target : Measure space) : Prop where
  nullCuts : uniform01.NullSet (fun point : UnitInterval =>
    ∃ cut ∈ checked.shares.cuts.map Prod.snd, point.val = cut.denote)
  answers : ∀ (point : UnitInterval) (prefixes : Nat → Int), Term.Reads point.val prefixes →
    (∀ cut ∈ checked.shares.cuts.map Prod.snd, point.val ≠ cut.denote) →
    ∃ fuel, checked.draw fallback prefixes fuel = some (checked.ideal fallback point)
  sound : ∀ (point : UnitInterval) (prefixes : Nat → Int), Term.Reads point.val prefixes →
    ∀ fuel value, checked.draw fallback prefixes fuel = some value →
      value = checked.ideal fallback point
  more : ∀ (prefixes : Nat → Int) (fuel more : Nat), fuel ≤ more →
    ∀ value, checked.draw fallback prefixes fuel = some value →
      checked.draw fallback prefixes more = some value
  law : ∀ region : Set β, space.Measurable region →
    uniform01 (fun point => region (checked.ideal fallback point)) = target region

theorem draw_law {β : Type} (checked : CheckedRows β) (space : Space β) (fallback : β) :
    checked.Guarantees space fallback
      ((Distributions.Categorical.Runtime.Code.law (checked.rows.map Prod.snd)).map
        (Inference.Exact.RuntimeTable.decode checked.rows fallback)
        (MeasurableMap.from_discrete space _)) := by
  refine ⟨Decoder.cuts_null _, ?_, ?_, ?_, ?_⟩
  · intro point prefixes reads apart
    obtain ⟨fuel, drawn⟩ := Decoder.draw_answers reads checked.shares.cuts (checked.shares.count - 1)
      checked.cuts_regular (fun step member =>
        apart step.2 (List.mem_map.mpr ⟨step, member, rfl⟩))
    refine ⟨fuel, ?_⟩
    unfold draw
    rw [drawn]
    exact congrArg some ((checked.decode_eq _ _).trans (checked.pick_eq _ _))
  · intro point prefixes reads fuel value drawn
    unfold draw at drawn
    cases found : Decoder.draw prefixes fuel checked.shares.cuts (checked.shares.count - 1) with
    | none => simp only [found, Option.map_none] at drawn; cases drawn
    | some position =>
        rw [found] at drawn
        have same := Option.some.inj drawn
        rw [← same]
        change (checked.table.weights.map Prod.fst).getD position fallback = _
        rw [checked.decode_eq, Decoder.draw_sound reads _ _ _ found]
        exact checked.pick_eq _ _
  · intro prefixes fuel more enough value drawn
    unfold draw at drawn ⊢
    cases found : Decoder.draw prefixes fuel checked.shares.cuts (checked.shares.count - 1) with
    | none => simp only [found, Option.map_none] at drawn; cases drawn
    | some position =>
        rw [Decoder.draw_more enough _ _ found]
        rw [found] at drawn
        exact drawn
  · intro region measurable
    have result := checked.shares.law checked.shares_realizes space fallback region measurable
    unfold ideal
    simp only [checked.shares.pick_eq_decodeValue checked.shares_realizes] at result
    exact result

theorem normalized_draw_law {β : Type} (checked : CheckedRows β) (space : Space β) (fallback : β)
    (defined : Measure.IsNormalizable (Inference.Exact.RuntimeTable.measure space checked.rows)) :
    checked.Guarantees space fallback
      (Measure.normalize (Inference.Exact.RuntimeTable.measure space checked.rows) defined) := by
  rw [← Inference.Exact.RuntimeTable.normalized space checked.rows fallback defined]
  exact checked.draw_law space fallback

end CheckedRows

namespace CheckedRows

theorem sampler_draw_law {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    (result : FirstOrder ty) (fallback : ChurchValue environment result)
    (meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons (.list (.product (.product result (.real .nonneg)) (.real .nonneg)))
        environment)
      result (Inference.Exact.RuntimeTable.samplerCode fallback.value))
    (checked : CheckedRows (ty.denote Carrier.Base.base)) (input : Env Carrier.Base.base context)
    (nonzero : Inference.Exact.RuntimeTable.mass checked.rows ≠ NNReal.zero) :
    checked.Guarantees result.space (fallback.eval input)
      (meaning.kernel
        (Surface.Derived.ListLaw.denoteEncode Carrier.Base.base
            (.product (.product ty (.real .nonneg)) (.real .nonneg))
            (Inference.Exact.RuntimeTable.prepare checked.rows),
          input)) := by
  rw [Inference.Exact.RuntimeTable.sampler_kernel result fallback meaning checked.rows input nonzero]
  exact checked.draw_law result.space (fallback.eval input)

theorem source_draw_law {α : Type} {parameters : Space α} {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty) {grade : Grade}
    {source : Code context grade ty} {encoding : Encoding (α := α) parameters environment}
    (certificate : Inference.Exact.RuntimeTable.Certificate environment result source encoding)
    (parameter : α) (checked : CheckedRows (ty.denote Carrier.Base.base))
    (realizes : checked.rows = certificate.enumerate parameter)
    (defined : Measure.IsNormalizable
      (certificate.sourceMeaning.kernel (encoding.encode parameter))) :
    checked.Guarantees result.space (certificate.fallback.eval (encoding.encode parameter))
      (Measure.normalize (certificate.sourceMeaning.kernel (encoding.encode parameter))
        defined) := by
  have same : Inference.Exact.RuntimeTable.measure result.space checked.rows =
      certificate.sourceMeaning.kernel (encoding.encode parameter) := by
    rw [realizes]
    exact (certificate.tableLaw parameter).symm
  have answer := checked.normalized_draw_law result.space
    (certificate.fallback.eval (encoding.encode parameter)) (same.symm ▸ defined)
  simpa only [same] using answer

end CheckedRows

namespace CheckedRows

theorem outcomes {β : Type} (checked : CheckedRows β) :
    checked.rows.map Prod.fst = checked.table.weights.map Prod.fst := by
  simp only [rows, List.map_map, Function.comp_def]

theorem sign {β : Type} (checked : CheckedRows β) :
    Distributions.Categorical.Runtime.Law.signValue (checked.rows.map Prod.snd) =
      checked.positive := by
  have answer := sign_of_decided checked.decided
  simpa only [rows, List.map_map, Function.comp_def] using answer

theorem build?_table {β : Type} (table : Table β)
    (regular : ∀ row ∈ table.weights, row.2.val.expression.Regular) (checked : CheckedRows β)
    (built : build? table regular = some checked) : checked.table = table := by
  unfold build? at built
  split at built
  · cases built
  · cases Option.some.inj built
    rfl

end CheckedRows

namespace CheckedRows

def rationalBuild? {β : Type} (table : Table β) : Option (CheckedRows β) :=
  match found : table.rational? with
  | none => none
  | some rational =>
      build? table (by
        intro row member
        rw [Table.rational?_spec found] at member
        obtain ⟨entry, _, rfl⟩ := List.mem_map.mp member
        trivial)

theorem rationalBuild?_table {β : Type} (table : Table β) (checked : CheckedRows β)
    (built : rationalBuild? table = some checked) : checked.table = table := by
  unfold rationalBuild? at built
  split at built
  · cases built
  · exact build?_table table _ checked built

end CheckedRows

namespace CheckedRows

theorem certificate_sampler_draw_law {α : Type} {parameters : Space α} {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty) {grade : Grade}
    {source : Code context grade ty} {encoding : Encoding parameters environment}
    (certificate : Inference.Exact.RuntimeTable.Certificate environment result source encoding)
    (meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons (.list (.product (.product result (.real .nonneg)) (.real .nonneg)))
        environment)
      result (Inference.Exact.RuntimeTable.samplerCode certificate.fallback.value))
    (parameter : α) (checked : CheckedRows (ty.denote Carrier.Base.base))
    (realizes : checked.rows = certificate.enumerate parameter)
    (nonzero : Inference.Exact.RuntimeTable.mass checked.rows ≠ NNReal.zero) :
    checked.Guarantees result.space (certificate.fallback.eval (encoding.encode parameter))
      (meaning.kernel
        (certificate.preparation.eval (encoding.encode parameter), encoding.encode parameter)) := by
  rw [certificate.realizes parameter, ← realizes]
  exact checked.sampler_draw_law result certificate.fallback meaning (encoding.encode parameter)
    nonzero

end CheckedRows

end RePPL.Execution.Tables.RuntimeDecoder
