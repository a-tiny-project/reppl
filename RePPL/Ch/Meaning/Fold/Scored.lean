module

public import RePPL.Ch.Meaning.Fold.Laws

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fold.Scored

open Probability Probability.QuasiBorel
open Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types

variable {context : Ctx} {grade : Grade} {ty : Ty}

def Weighted (code : Code context grade ty) (safe : Safe code Measure.Set.univ)
    (weight : (environment context).Carrier → Real.ENNReal)
    (value : (environment context).Carrier → (space ty).Carrier) : Prop :=
  ∀ input : (environment context).Carrier,
    Space.Monad.Laws.embed grade (space ty) (meaning code safe input) =
      SFinite.scale (space ty) (weight input, SFinite.pure (space ty) (value input))

section Consequences

variable {code : Code context grade ty} {safe : Safe code Measure.Set.univ}
  {weight weight' : (environment context).Carrier → Real.ENNReal}
  {value value' : (environment context).Carrier → (space ty).Carrier}

theorem weighted_congr (weighted : Weighted code safe weight value)
    (weights : ∀ input, weight input = weight' input)
    (values : ∀ input, value input = value' input) : Weighted code safe weight' value' :=
  fun input => (weighted input).trans
    ((congrArg
      (fun (factor : Real.ENNReal) =>
        SFinite.scale (space ty) (factor, SFinite.pure (space ty) (value input)))
      (weights input)).trans
      (congrArg
        (fun (point : (space ty).Carrier) =>
          SFinite.scale (space ty) (weight' input, SFinite.pure (space ty) point))
        (values input)))

theorem Weighted.mass (weighted : Weighted code safe weight value)
    (input : (environment context).Carrier) :
    SFinite.mass (space ty)
        (Space.Monad.Laws.embed grade (space ty) (meaning code safe input)) =
      weight input := by
  rw [weighted input, SFinite.mass_scale, SFinite.mass_pure]
  exact Real.ENNReal.mul_one _

theorem Weighted.concentrated (weighted : Weighted code safe weight value)
    (input : (environment context).Carrier) :
    SFinite.Concentrated
      (Space.Monad.Laws.embed grade (space ty) (meaning code safe input))
      (fun point => point = value input) := by
  rw [weighted input]
  exact SFinite.concentrated_scale _
    (SFinite.concentrated_pure (holds := fun point => point = value input) _ rfl)

end Consequences

theorem weighted_ret {value : Val context ty} (valueSafe : Safe value Measure.Set.univ)
    (safe : Safe (Phrase.ret value) Measure.Set.univ) :
    Weighted (Phrase.ret value) safe (fun _ => Real.ENNReal.one)
      (fun input => meaning value valueSafe input) :=
  fun input =>
    ((congrArg (Space.Monad.Laws.embed .prob (space ty))
      (Safe.Rules.ret_everywhere_of value safe valueSafe input)).trans
      (Space.Laws.embed_unit .prob _)).trans (SFinite.scale_one _).symm

theorem weighted_score {weight : Val context (.real .nonneg)}
    (weightSafe : Safe weight Measure.Set.univ)
    (safe : Safe (Phrase.score weight) Measure.Set.univ) :
    Weighted (Phrase.score weight) safe
      (fun input => Real.ENNReal.finite (meaning weight weightSafe input)) (fun _ => ()) := by
  intro input
  show Space.Monad.Laws.embed .sfin (space .unit)
      (meaning (Phrase.score weight) safe input) = _
  rw [Safe.Rules.score_apply weight safe weightSafe input, Space.Primitive.scoreValue_apply]
  exact SFinite.score_bind (Real.ENNReal.finite (meaning weight weightSafe input))
    (Hom.comp (SFinite.unit _) (Hom.constant _ (space .unit) ()))

theorem weighted_lift {code : Code context .prob ty} {safe : Safe code Measure.Set.univ}
    {weight : (environment context).Carrier → Real.ENNReal}
    {value : (environment context).Carrier → (space ty).Carrier}
    (weighted : Weighted code safe weight value)
    (lifted : Safe (Phrase.lift code) Measure.Set.univ) :
    Weighted (Phrase.lift code) lifted weight value := by
  intro input
  refine Eq.trans ?_ (weighted input)
  show meaning (Phrase.lift code) lifted input =
    Space.Monad.Laws.embed .prob (space ty) (meaning code safe input)
  rw [Safe.Meaning.meaning_apply, Safe.Meaning.meaning_apply]
  exact Safe.lift_apply code lifted _

theorem weighted_bind {left right : Grade} {first : Ty} {source : Code context left first}
    {body : Code (first :: context) right ty} {sourceSafe : Safe source Measure.Set.univ}
    {bodySafe : Safe body Measure.Set.univ}
    {sourceWeight : (environment context).Carrier → Real.ENNReal}
    {sourceValue : (environment context).Carrier → (space first).Carrier}
    {bodyWeight : (environment (first :: context)).Carrier → Real.ENNReal}
    {bodyValue : (environment (first :: context)).Carrier → (space ty).Carrier}
    (sourceWeighted : Weighted source sourceSafe sourceWeight sourceValue)
    (bodyWeighted : Weighted body bodySafe bodyWeight bodyValue)
    (safe : Safe (Phrase.bind source body) Measure.Set.univ) :
    Weighted (Phrase.bind source body) safe
      (fun input =>
        Real.ENNReal.mul (sourceWeight input) (bodyWeight (sourceValue input, input)))
      (fun input => bodyValue (sourceValue input, input)) := by
  intro input
  show Space.Monad.Laws.embed (Grade.join left right) (space ty)
      (meaning (Phrase.bind source body) safe input) = _
  rw [bind_embed_everywhere source body safe sourceSafe bodySafe input, sourceWeighted input,
    ← SFinite.scale_bind, SFinite.pure_bind]
  exact (congrArg (fun law => SFinite.scale (space ty) (sourceWeight input, law))
    (bodyWeighted (sourceValue input, input))).trans (SFinite.scale_scale _ _ _)

section Host

variable {α σ : Type}

def moves (move : α → σ → σ) (values : List α) (start : σ) : σ :=
  values.foldl (fun point y => move y point) start

noncomputable def weights (weight : α → σ → Real.ENNReal) (move : α → σ → σ) :
    List α → σ → Real.ENNReal
  | [], _ => Real.ENNReal.one
  | y :: values, point =>
      Real.ENNReal.mul (weight y point) (weights weight move values (move y point))

theorem weights_one (move : α → σ → σ) :
    ∀ (values : List α) (point : σ),
      weights (fun _ _ => Real.ENNReal.one) move values point = Real.ENNReal.one
  | [], _ => rfl
  | y :: values, point =>
      (congrArg (Real.ENNReal.mul Real.ENNReal.one)
        (weights_one move values (move y point))).trans
        (Real.ENNReal.one_mul Real.ENNReal.one)

end Host

section Fold

variable {element state : Ty}

theorem rest_weighted (step : Code (element :: state :: context) grade state)
    (stepSafe : Safe step Measure.Set.univ) (input : (environment context).Carrier)
    (weight : (space element).Carrier → (space state).Carrier → Real.ENNReal)
    (move : (space element).Carrier → (space state).Carrier → (space state).Carrier)
    (turns : ∀ (y : (space element).Carrier) (point : (space state).Carrier),
      Space.Monad.Laws.embed grade (space state) (meaning step stepSafe (y, point, input)) =
        SFinite.scale (space state)
          (weight y point, SFinite.pure (space state) (move y point))) :
    ∀ (values : List (space element).Carrier) (point : (space state).Carrier),
      Rule.Fold.rest step stepSafe input values point =
        SFinite.scale (space state)
          (weights weight move values point,
            SFinite.pure (space state) (moves move values point))
  | [], point => (SFinite.scale_one (SFinite.pure (space state) point)).symm
  | y :: values, point => by
      rw [Rule.Fold.rest_cons, turns y point, ← SFinite.scale_bind, SFinite.pure_bind]
      exact (congrArg (fun law => SFinite.scale (space state) (weight y point, law))
        (rest_weighted step stepSafe input weight move turns values (move y point))).trans
        (SFinite.scale_scale _ _ _)

theorem weighted_foldM {initial : Code context grade state}
    {step : Code (element :: state :: context) grade state} {ys : Val context (.list element)}
    {initialSafe : Safe initial Measure.Set.univ} {stepSafe : Safe step Measure.Set.univ}
    {initialWeight : (environment context).Carrier → Real.ENNReal}
    {initialValue : (environment context).Carrier → (space state).Carrier}
    {stepWeight : (environment (element :: state :: context)).Carrier → Real.ENNReal}
    {stepValue : (environment (element :: state :: context)).Carrier → (space state).Carrier}
    (starts : Weighted initial initialSafe initialWeight initialValue)
    (turns : Weighted step stepSafe stepWeight stepValue)
    (ysSafe : Safe ys Measure.Set.univ)
    (safe : Safe (Code.foldM initial step ys) Measure.Set.univ) :
    Weighted (Code.foldM initial step ys) safe
      (fun input =>
        Real.ENNReal.mul (initialWeight input)
          (weights
            (fun (y : (space element).Carrier) (point : (space state).Carrier) =>
              stepWeight (y, point, input))
            (fun (y : (space element).Carrier) (point : (space state).Carrier) =>
              stepValue (y, point, input))
            (FirstOrder.List.decode (meaning ys ysSafe input)) (initialValue input)))
      (fun input =>
        moves
          (fun (y : (space element).Carrier) (point : (space state).Carrier) =>
            stepValue (y, point, input))
          (FirstOrder.List.decode (meaning ys ysSafe input)) (initialValue input)) := by
  intro input
  show Space.Monad.Laws.embed grade (space state)
      (meaning (Code.foldM initial step ys) safe input) = _
  rw [Rule.foldM_embed initial step ys safe initialSafe stepSafe ysSafe input, starts input,
    ← SFinite.scale_bind, SFinite.pure_bind]
  exact (congrArg (fun law => SFinite.scale (space state) (initialWeight input, law))
    (rest_weighted step stepSafe input
      (fun (y : (space element).Carrier) (point : (space state).Carrier) =>
        stepWeight (y, point, input))
      (fun (y : (space element).Carrier) (point : (space state).Carrier) =>
        stepValue (y, point, input))
      (fun y point => turns (y, point, input))
      (FirstOrder.List.decode (meaning ys ysSafe input)) (initialValue input))).trans
    (SFinite.scale_scale _ _ _)

end Fold

def atProb : Judgment → Judgment
  | .code _ ty => .code .prob ty
  | .val ty => .val ty
  | .args types => .args types

def joined {first : Ty} :
    Option (Code context .prob first) → Option (Code (first :: context) .prob ty) →
      Option (Code context .prob ty)
  | some source, some body => some (Phrase.bind source body)
  | _, _ => none

def folded {element state : Ty} (ys : Val context (.list element)) :
    Option (Code context .prob state) →
      Option (Code (element :: state :: context) .prob state) →
      Option (Code context .prob state)
  | some initial, some step => some (Phrase.foldM initial step ys)
  | _, _ => none

def twin : {context : Ctx} → {judgment : Judgment} → Phrase context judgment →
    Option (Phrase context (atProb judgment))
  | _, _, .ret value => some (Phrase.ret value)
  | _, _, .score _ => some (Phrase.ret Phrase.unit)
  | _, _, .lift code => twin (judgment := .code .prob _) code
  | _, _, .bind source body => joined (twin source) (twin body)
  | _, _, .foldM initial step ys => folded ys (twin initial) (twin step)
  | _, _, _ => none

def unscored? (code : Code context grade ty) : Option (Code context .prob ty) :=
  twin code

def Parts : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Prop
  | _, _, .ret value => Safe value Measure.Set.univ
  | _, _, .score weight => Safe weight Measure.Set.univ
  | _, _, .lift code => Parts code
  | _, _, .bind source body => Parts source ∧ Parts body
  | _, _, .foldM initial step ys => Parts initial ∧ Parts step ∧ Safe ys Measure.Set.univ
  | _, _, _ => False

theorem parts_ret {value : Val context ty} (valueSafe : Safe value Measure.Set.univ) :
    Parts (Phrase.ret value) :=
  valueSafe

theorem parts_score {weight : Val context (.real .nonneg)}
    (weightSafe : Safe weight Measure.Set.univ) : Parts (Phrase.score weight) :=
  weightSafe

theorem parts_lift {code : Code context .prob ty} (parts : Parts code) :
    Parts (Phrase.lift code) :=
  parts

theorem parts_bind {left right : Grade} {first : Ty} {source : Code context left first}
    {body : Code (first :: context) right ty} (sourceParts : Parts source)
    (bodyParts : Parts body) : Parts (Phrase.bind source body) :=
  And.intro sourceParts bodyParts

theorem parts_foldM {element state : Ty} {initial : Code context grade state}
    {step : Code (element :: state :: context) grade state} {ys : Val context (.list element)}
    (initialParts : Parts initial) (stepParts : Parts step)
    (ysSafe : Safe ys Measure.Set.univ) : Parts (Phrase.foldM initial step ys) :=
  And.intro initialParts (And.intro stepParts ysSafe)

abbrev Sound (code : Code context grade ty) (found : Code context .prob ty) : Prop :=
  ∃ (safe : Safe code Measure.Set.univ) (foundSafe : Safe found Measure.Set.univ)
    (weight : (environment context).Carrier → Real.ENNReal)
    (value : (environment context).Carrier → (space ty).Carrier),
    Weighted code safe weight value ∧
      Weighted found foundSafe (fun _ => Real.ENNReal.one) value

def Claim : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Prop
  | _, .code _ _, code => ∃ found, unscored? code = some found ∧ Sound code found
  | _, _, _ => True

theorem parts_sound {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    Parts phrase → Claim phrase := by
  induction phrase with
  | ret value =>
      intro parts
      have valueSafe : Safe value Measure.Set.univ := parts
      show ∃ found, unscored? (Phrase.ret value) = some found ∧ Sound (Phrase.ret value) found
      exact ⟨Phrase.ret value, rfl, Safe.ret valueSafe, Safe.ret valueSafe, _, _,
        weighted_ret valueSafe _, weighted_ret valueSafe _⟩
  | score weight =>
      intro parts
      have weightSafe : Safe weight Measure.Set.univ := parts
      show ∃ found, unscored? (Phrase.score weight) = some found ∧
        Sound (Phrase.score weight) found
      exact ⟨Phrase.ret Phrase.unit, rfl, Safe.score weightSafe, Safe.ret Safe.unit, _, _,
        weighted_score weightSafe _,
        weighted_congr (weighted_ret Safe.unit _) (fun _ => rfl) (fun _ => rfl)⟩
  | lift code codeSound =>
      intro parts
      have codeParts : Parts code := parts
      have claim : ∃ found, unscored? code = some found ∧ Sound code found :=
        codeSound codeParts
      obtain ⟨found, isFound, safe, foundSafe, weight, value, weighted, foundWeighted⟩ := claim
      show ∃ found, unscored? (Phrase.lift code) = some found ∧ Sound (Phrase.lift code) found
      exact ⟨found, isFound, Safe.lift safe, foundSafe, weight, value,
        weighted_lift weighted _, foundWeighted⟩
  | bind source body sourceSound bodySound =>
      intro parts
      have both : Parts source ∧ Parts body := parts
      have sourceClaim : ∃ found, unscored? source = some found ∧ Sound source found :=
        sourceSound both.1
      have bodyClaim : ∃ found, unscored? body = some found ∧ Sound body found :=
        bodySound both.2
      obtain ⟨sourceFound, sourceIs, sourceSafe, sourceFoundSafe, sourceWeight, sourceValue,
        sourceWeighted, sourceFoundWeighted⟩ := sourceClaim
      obtain ⟨bodyFound, bodyIs, bodySafe, bodyFoundSafe, bodyWeight, bodyValue, bodyWeighted,
        bodyFoundWeighted⟩ := bodyClaim
      show ∃ found, unscored? (Phrase.bind source body) = some found ∧
        Sound (Phrase.bind source body) found
      refine ⟨Phrase.bind sourceFound bodyFound, ?_, Safe.bind sourceSafe bodySafe,
        Safe.bind sourceFoundSafe bodyFoundSafe, _, _,
        weighted_bind sourceWeighted bodyWeighted _, ?_⟩
      · exact (congrArg (fun found => joined found (unscored? body)) sourceIs).trans
          (congrArg (joined (some sourceFound)) bodyIs)
      · exact weighted_congr (weighted_bind sourceFoundWeighted bodyFoundWeighted _)
          (fun _ => Real.ENNReal.one_mul _) (fun _ => rfl)
  | foldM initial step ys initialSound stepSound =>
      intro parts
      have all : Parts initial ∧ Parts step ∧ Safe ys Measure.Set.univ := parts
      have initialClaim : ∃ found, unscored? initial = some found ∧ Sound initial found :=
        initialSound all.1
      have stepClaim : ∃ found, unscored? step = some found ∧ Sound step found :=
        stepSound all.2.1
      obtain ⟨initialFound, initialIs, initialSafe, initialFoundSafe, initialWeight,
        initialValue, initialWeighted, initialFoundWeighted⟩ := initialClaim
      obtain ⟨stepFound, stepIs, stepSafe, stepFoundSafe, stepWeight, stepValue, stepWeighted,
        stepFoundWeighted⟩ := stepClaim
      show ∃ found, unscored? (Phrase.foldM initial step ys) = some found ∧
        Sound (Phrase.foldM initial step ys) found
      refine ⟨Phrase.foldM initialFound stepFound ys, ?_,
        Rule.Fold.foldM_safe initialSafe stepSafe all.2.2,
        Rule.Fold.foldM_safe initialFoundSafe stepFoundSafe all.2.2, _, _,
        weighted_foldM initialWeighted stepWeighted all.2.2 _, ?_⟩
      · exact (congrArg (fun found => folded ys found (unscored? step)) initialIs).trans
          (congrArg (folded ys (some initialFound)) stepIs)
      · exact weighted_congr
          (weighted_foldM initialFoundWeighted stepFoundWeighted all.2.2 _)
          (fun _ =>
            (congrArg (Real.ENNReal.mul Real.ENNReal.one) (weights_one _ _ _)).trans
              (Real.ENNReal.one_mul _))
          (fun _ => rfl)
  | _ =>
      intro parts
      exact False.elim parts

theorem unscored_sound {code : Code context grade ty} {found : Code context .prob ty}
    (isFound : unscored? code = some found) (parts : Parts code) : Sound code found := by
  have claim : ∃ other, unscored? code = some other ∧ Sound code other :=
    parts_sound code parts
  obtain ⟨other, isOther, sound⟩ := claim
  have same : other = found := Option.some.inj (isOther.symm.trans isFound)
  exact (congrArg (Sound code) same).mp sound

theorem unscored_weighted {code : Code context grade ty} {found : Code context .prob ty}
    (isFound : unscored? code = some found) (parts : Parts code) :
    ∃ (safe : Safe code Measure.Set.univ) (foundSafe : Safe found Measure.Set.univ),
      ∀ input : (environment context).Carrier,
        ∃ (weight : Real.ENNReal) (point : (space ty).Carrier),
          Space.Monad.Laws.embed grade (space ty) (meaning code safe input) =
              SFinite.scale (space ty) (weight, SFinite.pure (space ty) point) ∧
            Space.Monad.Laws.embed .prob (space ty) (meaning found foundSafe input) =
              SFinite.pure (space ty) point := by
  obtain ⟨safe, foundSafe, weight, value, weighted, foundWeighted⟩ :=
    unscored_sound isFound parts
  exact ⟨safe, foundSafe, fun input =>
    ⟨weight input, value input, weighted input,
      (foundWeighted input).trans (SFinite.scale_one _)⟩⟩

theorem parts_unscored {code : Code context grade ty} (parts : Parts code) :
    ∃ found, unscored? code = some found ∧ Sound code found :=
  parts_sound code parts

end RePPL.Ch.Meaning.Fold.Scored
