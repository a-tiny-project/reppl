module

public import RePPL.Choir.Law.Region.Sampler
public import RePPL.Ch.Meaning.Rewrite
meta import Trust.Claim

@[expose] public section

/-! A successful spine rewrite records transformations of original syntax.
The trace carries the substitution at each original child; it does not recurse
on a substituted phrase or visit a discarded classifier arm. Resource and role
checks restrict which traces the worker admits, independently of their law.
-/

set_option autoImplicit false

namespace RePPL.Choir.Region

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Domain RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning RePPL.Ch.Meaning.Space.Operations RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Safe.Substitution RePPL.Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open Real.Construction.Dedekind

/-- Replacing the head after lifting is the worker's extended substitution
under the new branch binder. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.replaceHead_lift {source target : Ctx}
    {bound other : Ty} {judgment : Judgment} (phrase : Phrase (bound :: source) judgment)
    (substitution : Substitution source target) (value : Val (other :: target) bound) :
    (phrase.subst substitution.lift).subst (Substitution.replaceHead value) =
      phrase.subst (Substitution.push (substitution.rename (Renaming.weaken other)) value) := by
  rw [Phrase.subst_comp]
  apply congrArg (Phrase.subst phrase)
  funext ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      change ((substitution boundVar).weaken bound).subst (Substitution.replaceHead value) =
        (substitution boundVar).rename (Renaming.weaken other)
      rw [Phrase.weaken, Phrase.subst_rename]
      exact Phrase.subst_ofRenaming _ _

/-- A built finite region's total-normalizer tag is the explicit zero/ok
classifier value. The generated sampler is safe independently of source
support; no infinite arm is assigned a meaning outside the empty region. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.normalize_built_replaces {context : Ctx}
    {result : Ty} (region : Code context .sfin result) (weight : Val context (.real .nonneg))
    (sampler : Code context .prob result)
    (found : Dialect.Region.build region Dialect.Region.one = some (weight, sampler)) :
    Rewrite.LawRefines (Code.normalizeTotal region)
      (.ret (.valueSumCases
        (.classify .positive (.widen (d := .nonneg) (e := .all)
            (by decide) weight)) (.inr (.inl .unit))
        (.inl (.thunk (sampler.weaken (.real .positive)))))) := by
  classical
  let tag : Val context (Normalized result) :=
    .valueSumCases (.classify .positive (.widen (d := .nonneg) (e := .all) (by decide) weight))
      (.inr (.inl .unit)) (.inl (.thunk (sampler.weaken (.real .positive))))
  have weightGlobal : Safe weight Measure.Set.univ := Dialect.Region.build_mass_safe found _
  have samplerGlobal : Safe sampler Measure.Set.univ := Dialect.Region.build_sampler_safe found _
  have weakened := rename sampler (Renaming.weaken (.real .positive)) samplerGlobal
  have positiveGlobal : Safe
      (.inl (.thunk (sampler.weaken (.real .positive))) : Val ((.real .positive) :: context) (Normalized result))
      Measure.Set.univ := Safe.inl (Safe.thunk weakened)
  have scrutineeGlobal : Safe (Phrase.classify .positive (Phrase.widen (d := .nonneg) (e := .all) (by decide) weight)) Measure.Set.univ :=
    Safe.unary _ (Safe.unary _ weightGlobal)
  have zeroGlobal : Safe (.inr (.inl .unit) : Val (.unit :: context) (Normalized result))
      Measure.Set.univ := Safe.inr (Safe.inl Safe.unit)
  have tagGlobal : Safe tag Measure.Set.univ :=
    Safe.valueSumCasesOn scrutineeGlobal
      (safe_restrict (larger := Measure.Set.univ) _ (fun _ _ => trivial) zeroGlobal)
      (safe_restrict (larger := Measure.Set.univ) _ (fun _ _ => trivial) positiveGlobal)
  have tagRead (input : (environment context).Carrier) :
      Meaning.meaning tag tagGlobal input =
        if Meaning.meaning weight weightGlobal input = Real.NNReal.zero then
          Sum.inr (Sum.inl ()) else Sum.inl (Meaning.meaning sampler samplerGlobal input) := by
    rw [Values.valueSumCases_apply _ _ _ tagGlobal scrutineeGlobal zeroGlobal positiveGlobal
      input, sumCases_apply]
    have branch (positive : (space (.real .positive)).Carrier) :
        Meaning.meaning
            (.inl (.thunk (sampler.weaken (.real .positive)))) positiveGlobal (positive, input) =
          Sum.inl (Meaning.meaning sampler samplerGlobal input) := by
      rw [Rules.inl_apply _ positiveGlobal (Safe.thunk weakened),
        Values.thunk_apply (sampler.weaken (.real .positive)) _ weakened]
      simp only [Phrase.weaken]
      rw [Meaning.rename_at sampler samplerGlobal (Renaming.weaken (.real .positive)) weakened
        (positive, input) input (fun _ => rfl)]
    have classified : Meaning.meaning (.classify .positive (.widen (d := .nonneg) (e := .all) (by decide) weight))
        scrutineeGlobal input =
      Carrier.Base.base.classify .positive (Meaning.meaning weight weightGlobal input).val := by
      rw [Values.unary_apply _ _ scrutineeGlobal (Safe.unary _ weightGlobal),
        Values.unary_apply _ _ _ weightGlobal]
      rfl
    rw [classified]
    by_cases vanishes : Meaning.meaning weight weightGlobal input = Real.NNReal.zero
    · have off : ¬lt zero (Meaning.meaning weight weightGlobal input).val := by
        rw [vanishes]
        change ¬lt zero Real.NNReal.zero.toReal
        rw [Real.NNReal.toReal_zero]
        exact lt_irrefl zero
      rw [Carrier.Uniform.toPositive_of_not_positive off, ite_eq_left vanishes]
      dsimp only
      rw [Rules.inr_apply _ zeroGlobal (Safe.inl Safe.unit),
        Rules.inl_apply _ (Safe.inl Safe.unit) Safe.unit]
      rfl
    · have positive : lt zero (Meaning.meaning weight weightGlobal input).val := by
        apply Classical.byContradiction
        intro off
        apply vanishes
        apply Real.NNReal.ext
        exact le_antisymm (Measure.Real.not_lt_iff_le.mp off)
          (Meaning.meaning weight weightGlobal input).property
      rw [Carrier.Uniform.toPositive_of_positive positive, ite_eq_right vanishes]
      exact branch _
  intro scope safe
  have foundSample : Dialect.Region.sample region = some sampler := by simp only [Dialect.Region.sample, found, Option.map_some]
  obtain ⟨originalWeight, weightSafe, samplerSafe, foundMass, classification⟩ :=
    Dialect.Region.sample_classification foundSample scope safe.normalizeTotal_body
  have exactMass : Dialect.Region.mass region = some weight := by simp only [Dialect.Region.mass, found, Option.map_some]
  have sameWeight := Option.some.inj (foundMass.symm.trans exactMass)
  subst originalWeight
  let tagSafe : Safe tag scope := safe_restrict tag (fun _ _ => trivial) tagGlobal
  refine ⟨ret tagSafe, Hom.ext fun point => ?_⟩
  rw [ret_apply, normalizeTotal_apply region safe safe.normalizeTotal_body point]
  apply congrArg (Laws.unit .prob (space (Normalized result)))
  rw [Meaning.meaningOn_eq_meaning tag tagGlobal tagSafe point, tagRead point.val,
    classification point,
    Meaning.meaningOn_eq_meaning weight weightGlobal weightSafe point,
    Meaning.meaningOn_eq_meaning sampler samplerGlobal samplerSafe point]
  by_cases vanishes : Meaning.meaning weight weightGlobal point.val = Real.NNReal.zero
  · simp only [ite_eq_left vanishes]
    rfl
  · simp only [ite_eq_right vanishes]
    rfl

private theorem _root_.RePPL.Choir.Dialect.Region.rat_meaning_zero_iff {context : Ctx}
    (rational : RatIn .nonneg) (scope : Region context)
    (safe : Safe (Phrase.rat .nonneg rational) scope) (point : scope.space.Carrier) :
    meaningOn (Phrase.rat .nonneg rational) scope safe point = Real.NNReal.zero ↔
      rational = ⟨0, rfl⟩ := by
  rw [literalOn_apply]
  change Real.NNReal.ofRat rational.val (Domain.holdsRat_nonneg rational.property) =
    Real.NNReal.zero ↔ _
  constructor
  · intro equal
    apply Subtype.ext
    exact Real.NNReal.ofRat_injective (equal.trans Real.NNReal.ofRat_zero.symm)
  · intro equal
    subst equal
    exact Real.NNReal.ofRat_zero

/-- A built region with literal mass has its selected total-normalizer tag.
The zero outcome remains distinct from the successful sampler outcome. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.normalize_built_literal_replaces
    {context : Ctx} {result : Ty} (region : Code context .sfin result)
    (sampler : Code context .prob result) (rational : RatIn .nonneg)
    (found : Dialect.Region.build region Dialect.Region.one =
      some (.rat .nonneg rational, sampler)) :
    Rewrite.LawRefines (Code.normalizeTotal region)
      (.ret (if rational = ⟨0, rfl⟩ then (.inr (.inl .unit) : Val context (Normalized result))
      else .inl (.thunk sampler))) := by
  classical
  intro scope safe
  have foundSample : Dialect.Region.sample region = some sampler := by simp only [Dialect.Region.sample, found, Option.map_some]
  obtain ⟨weight, weightSafe, samplerSafe, foundMass, classification⟩ :=
    Dialect.Region.sample_classification foundSample scope safe.normalizeTotal_body
  have exactMass : Dialect.Region.mass region = some (.rat .nonneg rational) := by
    simp only [Dialect.Region.mass, found, Option.map_some]
  have sameWeight := Option.some.inj (foundMass.symm.trans exactMass)
  subst weight
  by_cases zero : rational = ⟨0, rfl⟩
  · simp only [ite_eq_left zero]
    refine ⟨ret (Safe.inr (Safe.inl Safe.unit)), Hom.ext fun point => ?_⟩
    rw [ret_apply, normalizeTotal_apply region safe safe.normalizeTotal_body point]
    apply congrArg (Laws.unit .prob (space (Normalized result)))
    rw [classification point, ite_eq_left ((Dialect.Region.rat_meaning_zero_iff rational scope weightSafe point).mpr zero),
      inrOn_apply _ _ (Safe.inl Safe.unit), inlOn_apply _ _ Safe.unit]
    rfl
  · simp only [ite_eq_right zero]
    refine ⟨ret (Safe.inl (Safe.thunk samplerSafe)), Hom.ext fun point => ?_⟩
    rw [ret_apply, normalizeTotal_apply region safe safe.normalizeTotal_body point]
    apply congrArg (Laws.unit .prob (space (Normalized result)))
    rw [classification point, ite_eq_right (fun equal => zero
      ((Dialect.Region.rat_meaning_zero_iff rational scope weightSafe point).mp equal)),
      inlOn_apply _ _ (Safe.thunk samplerSafe),
      thunkOn_apply _ _ samplerSafe]
    rfl

/-- The executable worker returns the structural trace with its phrase.
The certificate is proof data; its public result still contains the phrase
and the same detailed refusal. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.rewriteAt_trace {context : Ctx}
    {judgment : Judgment} (phrase : Phrase context judgment) (rewritten : Phrase context judgment)
    (found : Dialect.Region.rewriteAt phrase = some rewritten) :
    Dialect.Region.RewriteTrace phrase rewritten := by
  cases ran : (Dialect.Region.rewriteWithForm phrase Substitution.id Dialect.Region.Roles.ordinary Lower.Thunk.Images.id Dialect.Region.SamplerRefs.empty .identity).run (Dialect.Region.WorkState.initial phrase) with
  | error reason =>
      simp only [Dialect.Region.rewriteAt, Dialect.Region.rewriteAtResult, ran] at found
      change (none : Option (Phrase context judgment)) = some rewritten at found
      cases found
  | ok output =>
      simp only [Dialect.Region.rewriteAt, Dialect.Region.rewriteAtResult, ran, Except.map,
        Except.toOption] at found
      cases found
      simpa only [Phrase.subst_id] using output.1.property

/-- A lift transports a regional replacement using the named lift law. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.replaces_lift {context : Ctx} {result : Ty}
    {first second : Code context .prob result} (replacement : Rewrite.LawRefines first second) :
    Rewrite.LawRefines (.lift first) (.lift second) := by
  intro region safe
  obtain ⟨secondSafe, equal⟩ := replacement region safe.lift_body
  refine ⟨lift secondSafe, Hom.ext fun point => ?_⟩
  rw [lift_apply, lift_apply]
  exact congrArg SFinite.ofProbability (congrArg (fun law => law point) equal)

/-- A promotion transports a regional replacement: the replacement keeps its
body's law, so it keeps that law's mass one and its promoted reading. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.replaces_promote {context : Ctx}
    {result : Ty} {first second : Code context .sfin result}
    (replacement : Rewrite.LawRefines first second) :
    Rewrite.LawRefines (.promote first) (.promote second) := by
  intro region safe
  obtain ⟨secondSafe, equal⟩ := replacement region safe.promote_body
  refine ⟨promoteOn secondSafe fun point => ?_, Hom.ext fun point => ?_⟩
  · rw [equal]
    exact safe.promote_probability point
  · apply SFinite.ofProbability_injective
    rw [promoteOn_apply _ _ secondSafe, promoteOn_apply _ _ safe.promote_body]
    exact congrArg (fun law => law point) equal

/-- Forcing the substituted thunk reads its body on the same region. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.replaces_force_thunk {context : Ctx}
    {result : Ty} {grade : Grade} (body : Code context grade result) :
    Rewrite.LawRefines (.force (.thunk body)) body := by
  intro region safe
  obtain ⟨same, equal⟩ := force_thunk_safe body region
  let bodySafe := same.mp safe
  exact ⟨bodySafe, (equal bodySafe).symm⟩

/-- Every structural trace preserves safety and meaning on every region.
Known classifiers use only their selected branch. The normalizer distributes
its continuation by the generic regional bind/value-case law. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.RewriteTrace.replaces {context : Ctx}
    {judgment : Judgment} {phrase rewritten : Phrase context judgment}
    (trace : Dialect.Region.RewriteTrace phrase rewritten) :
    Rewrite.LawRefines phrase rewritten := by
  induction trace with
  | unchanged => exact Rewrite.LawRefines.refl _
  | force boundVar substitution sampler image =>
      change Rewrite.LawRefines (.force (substitution boundVar)) sampler
      rw [image]
      exact Dialect.Region.replaces_force_thunk sampler
  | bind _ _ sourceIH bodyIH =>
      exact (Rewrite.bind_source_lawRefines _ sourceIH).trans
        (Rewrite.bind_congr_lawRefines _ bodyIH)
  | @left source target left right result grade scrutinee first second substitution value rewritten
      image _ selectedIH =>
      change Rewrite.LawRefines
        (.sumCases (scrutinee.subst substitution) (first.subst substitution.lift)
          (second.subst substitution.lift)) rewritten
      rw [image]
      intro region safe
      obtain ⟨selectedSafe, equal⟩ := Region.sumCases_inl_safe value
        (first.subst substitution.lift) (second.subst substitution.lift) safe
        safe.sumCases_scrutinee.inl_child
      have replacement : Rewrite.LawRefines ((first.subst substitution.lift).instantiate value)
          rewritten := by
        rw [Lower.Thunk.instantiate_lift]
        exact selectedIH
      obtain ⟨rewrittenSafe, replaced⟩ := replacement region selectedSafe
      exact ⟨rewrittenSafe, replaced.trans (Hom.ext equal).symm⟩
  | @right source target left right result grade scrutinee first second substitution value rewritten
      image _ selectedIH =>
      change Rewrite.LawRefines
        (.sumCases (scrutinee.subst substitution) (first.subst substitution.lift)
          (second.subst substitution.lift)) rewritten
      rw [image]
      intro region safe
      obtain ⟨selectedSafe, equal⟩ := Region.sumCases_inr_safe value
        (first.subst substitution.lift) (second.subst substitution.lift) safe
        safe.sumCases_scrutinee.inr_child
      have replacement : Rewrite.LawRefines ((second.subst substitution.lift).instantiate value)
          rewritten := by
        rw [Lower.Thunk.instantiate_lift]
        exact selectedIH
      obtain ⟨rewrittenSafe, replaced⟩ := replacement region selectedSafe
      exact ⟨rewrittenSafe, replaced.trans (Hom.ext equal).symm⟩
  | cases _ _ firstIH secondIH => exact Rewrite.sumCases_congr_lawRefines _ firstIH secondIH
  | vmap _ bodyIH => exact Rewrite.vmap_congr_lawRefines _ bodyIH
  | lift _ bodyIH => exact Dialect.Region.replaces_lift bodyIH
  | promote _ bodyIH => exact Dialect.Region.replaces_promote bodyIH
  | @normalize source target normalized result grade region body substitution weight sampler
      zero positive found _ _ zeroIH positiveIH =>
      have first := Rewrite.bind_source_lawRefines (body.subst substitution.lift)
        (Dialect.Region.normalize_built_replaces (region.subst substitution) weight sampler found)
      have classify := Rewrite.ret_valueSumCases_bind_lawRefines
        (.classify .positive (.widen (d := .nonneg) (e := .all)
            (by decide) weight)) (.inr (.inl .unit) : Val (.unit :: target) (Normalized normalized))
        (.inl (.thunk (sampler.weaken (.real .positive)))) (body.subst substitution.lift)
      have zeroReplacement : Rewrite.LawRefines
          ((body.subst substitution.lift).subst (Substitution.replaceHead (.inr (.inl .unit))))
          zero := by
        rw [Dialect.Region.replaceHead_lift]
        exact zeroIH
      have positiveReplacement : Rewrite.LawRefines
          ((body.subst substitution.lift).subst
            (Substitution.replaceHead (.inl (.thunk (sampler.weaken (.real .positive))))))
          positive := by
        rw [Dialect.Region.replaceHead_lift]
        exact positiveIH
      exact first.trans
        (classify.trans (Rewrite.sumCases_congr_lawRefines _ zeroReplacement positiveReplacement))
  | @normalizeZero source target normalized result grade region body substitution weight sampler
      rewritten found literal _ selectedIH =>
      have built : Dialect.Region.build (region.subst substitution) Dialect.Region.one =
          some (.rat .nonneg ⟨0, rfl⟩, sampler) := by
        rw [← literal]
        exact found
      have normalization := Dialect.Region.normalize_built_literal_replaces
        (region.subst substitution) sampler ⟨0, rfl⟩ built

      have first := Rewrite.bind_source_lawRefines (body.subst substitution.lift) normalization
      have select := Rewrite.ret_bind_lawRefines
        (Rewrite.LawRefines.refl (.inr (.inl .unit) : Val target (Normalized normalized)))
        (body.subst substitution.lift)
      have replacement : Rewrite.LawRefines
          ((body.subst substitution.lift).instantiate (.inr (.inl .unit))) rewritten := by
        rw [Lower.Thunk.instantiate_lift]
        exact selectedIH
      exact first.trans (select.trans replacement)
  | @normalizePositive source target normalized result grade region body substitution weight sampler
      rational rewritten found literal nonzero _ selectedIH =>
      have built : Dialect.Region.build (region.subst substitution) Dialect.Region.one =
          some (.rat .nonneg rational, sampler) := by
        rw [← literal]
        exact found
      have normalization := Dialect.Region.normalize_built_literal_replaces
        (region.subst substitution) sampler rational built
      simp only [ite_eq_right nonzero] at normalization
      have first := Rewrite.bind_source_lawRefines (body.subst substitution.lift) normalization
      have select := Rewrite.ret_bind_lawRefines
        (Rewrite.LawRefines.refl (.inl (.thunk sampler) : Val target (Normalized normalized)))
        (body.subst substitution.lift)
      have replacement : Rewrite.LawRefines
          ((body.subst substitution.lift).instantiate (.inl (.thunk sampler))) rewritten := by
        rw [Lower.Thunk.instantiate_lift]
        exact selectedIH
      exact first.trans (select.trans replacement)

/-- A successful executable spine rewrite is safe on the original region and
has the same meaning there, at arbitrary judgment and higher-order context. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.rewriteAt_replaces {context : Ctx}
    {judgment : Judgment} (phrase rewritten : Phrase context judgment)
    (found : Dialect.Region.rewriteAt phrase = some rewritten) :
    Rewrite.LawRefines phrase rewritten := by
  exact (Dialect.Region.rewriteAt_trace phrase rewritten found).replaces

/-- A successful spine rewrite is safe on the caller's original region. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.rewriteAt_safe {context : Ctx}
    {judgment : Judgment} {phrase rewritten : Phrase context judgment}
    (found : Dialect.Region.rewriteAt phrase = some rewritten) (scope : Region context)
    (safe : Safe phrase scope) : Safe rewritten scope :=
  (Dialect.Region.rewriteAt_replaces phrase rewritten found scope safe).choose

/-- A successful spine rewrite has the source's meaning on its safe region.
The reading of the replacement can be supplied independently. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.meaningOn_rewriteAt {context : Ctx}
    {judgment : Judgment} {phrase rewritten : Phrase context judgment}
    (found : Dialect.Region.rewriteAt phrase = some rewritten) (scope : Region context)
    (safe : Safe phrase scope) (rewrittenSafe : Safe rewritten scope) :
    meaningOn rewritten scope rewrittenSafe = meaningOn phrase scope safe :=
  (Dialect.Region.rewriteAt_replaces phrase rewritten found scope safe).choose_spec

/-- The evaluation-budget wrapper only filters successful spine rewrites. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.rewriteAt_of_rewrite {context : Ctx}
    {result : Ty} {code rewritten : Code context .prob result}
    (found : Dialect.Region.rewrite code = some rewritten) :
    Dialect.Region.rewriteAt code = some rewritten := by
  unfold Dialect.Region.rewriteAt
  rw [Dialect.Region.rewriteAtResult_of_rewrite found]
  rfl

/-- A budget-admitted program rewrite is safe on every region of its source. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.rewrite_safe {context : Ctx} {result : Ty}
    {code rewritten : Code context .prob result}
    (found : Dialect.Region.rewrite code = some rewritten) (scope : Region context)
    (safe : Safe code scope) : Safe rewritten scope :=
  Dialect.Region.rewriteAt_safe (Dialect.Region.rewriteAt_of_rewrite found) scope safe

/-- The evaluation budget adds no new semantic restriction to a successful
program rewrite.

If `rewrite` returns `rewritten`, both probability programs have the same
quasi-Borel meaning on `scope`, the specified set of input environments.
The two `Safe` proofs justify their interpretations there. `meaningOn`
restricts the semantic map to that region. The equality is between these
maps, so it holds for every input in the region. Success of the bounded
rewriting procedure is a premise. The theorem does not assert that every
program can be rewritten or that a native run realizes this meaning. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.meaningOn_rewrite {context : Ctx}
    {result : Ty} {code rewritten : Code context .prob result}
    (found : Dialect.Region.rewrite code = some rewritten) (scope : Region context)
    (safe : Safe code scope) (rewrittenSafe : Safe rewritten scope) :
    meaningOn rewritten scope rewrittenSafe = meaningOn code scope safe :=
  Dialect.Region.meaningOn_rewriteAt (Dialect.Region.rewriteAt_of_rewrite found) scope safe
    rewrittenSafe

end RePPL.Choir.Region
