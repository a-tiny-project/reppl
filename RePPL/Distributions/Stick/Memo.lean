module
meta import Trust.Claim

public import RePPL.Distributions.Stick.Support
public import RePPL.Distributions.Beta.Law
public import RePPL.Ch.Meaning.Safe.Region
public import Probability.Measure.Stick.PitmanYorExhaust

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Stick.Memo

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Comparison RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.FirstOrder.Values RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Space.Countable RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Safe.Values
open Probability Probability.QuasiBorel
open Probability.Real.Construction.Dedekind

abbrev betaImages {context : Ctx} (first second : Val context (.real .positive)) :
    Substitution [(.real .positive), (.real .positive)] context
  | _, .head => second
  | _, .tail .head => first

@[trust_claim] theorem betaImages_safe {context : Ctx}
    (first second : Val context (.real .positive)) (firstSafe : Safe first Measure.Set.univ)
    (secondSafe : Safe second Measure.Set.univ) :
    ∀ {ty : Ty} (v : Var [(.real .positive), (.real .positive)] ty),
      Safe (betaImages first second v) Measure.Set.univ
  | _, .head => secondSafe
  | _, .tail .head => firstSafe

def betaCall {context : Ctx} (first second : Val context (.real .positive)) :
    Code context .prob (.real .positive) :=
  ch% Beta.Code.gammaRatio.subst (betaImages first second)

@[trust_claim] theorem betaCall_safe {context : Ctx} (first second : Val context (.real .positive))
    (firstSafe : Safe first Measure.Set.univ) (secondSafe : Safe second Measure.Set.univ) :
    Safe (betaCall first second) Measure.Set.univ :=
  Safe.subst Beta.Code.gammaRatio (betaImages first second)
    (betaImages_safe first second firstSafe secondSafe) Beta.Law.gammaRatio_safe

@[trust_claim] theorem betaCall_read {context : Ctx} (first second : Val context (.real .positive))
    (firstSafe : Safe first Measure.Set.univ) (secondSafe : Safe second Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (betaCall first second) (betaCall_safe first second firstSafe secondSafe) input =
      Beta.Code.value (meaning second secondSafe input, meaning first firstSafe input, ()) := by
  exact (subst_at Beta.Code.gammaRatio Beta.Law.gammaRatio_safe (betaImages first second)
      (betaImages_safe first second firstSafe secondSafe) _ input
      (meaning second secondSafe input, meaning first firstSafe input, ()) (fun {ty} v => by
        cases v with
        | head => rfl
        | tail v =>
            cases v with
            | head => rfl
            | tail v => nomatch v)).trans (Beta.Law.gammaRatio_law _ _)

def memoBeta {context : Ctx} (first second : Val (.nat :: context) (.real .positive)) :
    Code context .prob (.arrow .nat (.real .positive)) :=
  ch% mem fun (key : ℕ) => betaCall first second

@[trust_claim] theorem memoBeta_safe {context : Ctx}
    (first second : Val (.nat :: context) (.real .positive))
    (firstSafe : Safe first Measure.Set.univ) (secondSafe : Safe second Measure.Set.univ) :
    Safe (memoBeta first second) Measure.Set.univ :=
  Safe.mem_firstOrder .nat (betaCall_safe first second firstSafe secondSafe) (.real .positive)

noncomputable def tableRaw (table : (space (.arrow .nat (.real .positive))).Carrier) :
    Nat → Measure.Real.Carrier :=
  fun i => (table i).val

@[trust_claim] theorem tableRaw_measurable :
    Measure.MeasurableMap (space (.arrow .nat (.real .positive))).toMeasurable
      (Measure.Space.pi fun _ : Nat => Measure.Real.borel) tableRaw :=
  Measure.MeasurableMap.comp (Measure.Space.pi_map (fun _ => Gamma.Code.inclusion.measurable))
    (toAtomic_measurable (.memo .nat (.real .positive)))

@[trust_claim] theorem betaValue_real (second first : (space (.real .positive)).Carrier) :
    (lawMeasure .prob (.real .positive) (Beta.Code.value (second, first, ()))).map
        Gamma.Code.inclusion.function Gamma.Code.inclusion.measurable =
      Analysis.Beta.law first.val second.val := by
  have read : lawMeasure .prob (.real .positive) (Beta.Code.value (second, first, ())) =
      (Analysis.Beta.law first.val second.val).comap Gamma.Code.inclusion := by
    change (Probability.StandardBorel.toGiry _ (Probability.map (toAtomic (.real .positive))
      (Beta.Code.value (second, first, ())))).val = _
    rw [show toAtomic (.real .positive) = Hom.identity _ from Hom.ext fun _ => rfl,
      Probability.map_id]
    exact Beta.Code.value_toGiry _
  rw [read]
  exact Analysis.Beta.law_comap_map first.property second.property

@[trust_claim] theorem memoBeta_product {context : Ctx}
    (first second : Val (.nat :: context) (.real .positive))
    (firstSafe : Safe first Measure.Set.univ) (secondSafe : Safe second Measure.Set.univ)
    (input : (environment context).Carrier) :
    Measure.Pi.IsProduct
      ((SFinite.ofProbability (meaning (memoBeta first second)
          (memoBeta_safe first second firstSafe secondSafe) input)).val.map
        tableRaw tableRaw_measurable)
      (fun i =>
        Analysis.Beta.law (meaning first firstSafe (i, input)).val
          (meaning second secondSafe (i, input)).val) := by
  have product :=
    (memValue_isProduct .nat (.real .positive)
        (meaning (betaCall first second) (betaCall_safe first second firstSafe secondSafe))
        input).map
      (fun _ => Gamma.Code.inclusion.function) (fun _ => Gamma.Code.inclusion.measurable)
  have read := congrArg (fun hom => Hom.toFun hom input)
    (Values.mem_firstOrder .nat (betaCall first second)
      (betaCall_safe first second firstSafe secondSafe) (.real .positive))
  change meaning (memoBeta first second) _ input = _ at read
  rw [read]
  change Measure.Pi.IsProduct
    ((lawMeasure .prob (.memo .nat (.real .positive))
      (memValue .nat (.real .positive) (meaning (betaCall first second)
        (betaCall_safe first second firstSafe secondSafe)) input)).map _ _)
    (fun i => (lawMeasure .prob (.real .positive) (meaning (betaCall first second)
      (betaCall_safe first second firstSafe secondSafe) (i, input))).map _ _) at product
  rw [lawMeasure_eq .prob (.memo .nat (.real .positive))] at product
  have composed := Measure.Measure.map_comp
    (SFinite.ofProbability (memValue .nat (.real .positive)
      (meaning (betaCall first second) (betaCall_safe first second firstSafe secondSafe))
      input)).val
    (toAtomic (.memo .nat (.real .positive))).toFun
    (fun point : Nat → (Ty.real .positive).denote Carrier.Base.base => fun i => (point i).val)
    (toAtomic_measurable (.memo .nat (.real .positive)))
    (Measure.Space.pi_map (fun _ => Gamma.Code.inclusion.measurable))
  have same :
      (((Laws.embed .prob (space (.arrow .nat (.real .positive)))) (memValue .nat (.real .positive)
                (meaning (betaCall first second) (betaCall_safe first second firstSafe secondSafe))
                input)).val.map
              (toAtomic (.memo .nat (.real .positive)))
              (toAtomic_measurable (.memo .nat (.real .positive)))).map
            (fun point key => Gamma.Code.inclusion.function (point key))
            (Measure.Space.pi_map (fun _ => Gamma.Code.inclusion.measurable)) =
          (SFinite.ofProbability (memValue .nat (.real .positive)
              (meaning (betaCall first second) (betaCall_safe first second firstSafe secondSafe))
              input)).val.map
            tableRaw tableRaw_measurable := composed
  have mappedProduct := Eq.mp
    (congrArg
      (fun measure =>
        Measure.Pi.IsProduct measure (fun i : Nat =>
          (lawMeasure .prob (.real .positive)
              (meaning (betaCall first second) (betaCall_safe first second firstSafe secondSafe)
                (i, input))).map
            Gamma.Code.inclusion.function Gamma.Code.inclusion.measurable))
      same)
    product
  exact mappedProduct.congr_laws fun i => by
    rw [betaCall_read first second firstSafe secondSafe (i, input)]
    exact betaValue_real _ _

@[trust_claim] theorem memoBeta_pitmanYor_product {context : Ctx}
    (first second : Val (.nat :: context) (.real .positive))
    (firstSafe : Safe first Measure.Set.univ) (secondSafe : Safe second Measure.Set.univ)
    (input : (environment context).Carrier) (theta discount : Measure.Real.Carrier)
    (firstShape : ∀ i : Nat, (meaning first firstSafe (i, input)).val = sub one discount)
    (secondShape : ∀ i : Nat,
      (meaning second secondSafe (i, input)).val =
        add theta (mul (selection.ofRat ((i + 1 : Nat) : Rat)) discount)) :
    Measure.Pi.IsProduct
      ((SFinite.ofProbability (meaning (memoBeta first second)
          (memoBeta_safe first second firstSafe secondSafe) input)).val.map
        tableRaw tableRaw_measurable)
      (Measure.Stick.pitmanYorLaws theta discount) :=
  (memoBeta_product first second firstSafe secondSafe input).congr_laws fun i => by
    rw [firstShape, secondShape]
    rfl

@[trust_claim] theorem memoBeta_ae_good {context : Ctx}
    (first second : Val (.nat :: context) (.real .positive))
    (firstSafe : Safe first Measure.Set.univ) (secondSafe : Safe second Measure.Set.univ)
    (input : (environment context).Carrier) (theta discount : Measure.Real.Carrier)
    (discountNonnegative : le zero discount) (discountBelowOne : lt discount one)
    (thetaAdmissible : lt (neg discount) theta)
    (firstShape : ∀ i : Nat, (meaning first firstSafe (i, input)).val = sub one discount)
    (secondShape : ∀ i : Nat,
      (meaning second secondSafe (i, input)).val =
        add theta (mul (selection.ofRat ((i + 1 : Nat) : Rat)) discount)) :
    (SFinite.ofProbability (meaning (memoBeta first second)
        (memoBeta_safe first second firstSafe secondSafe) input)).val.AE
      (fun table => Support.GoodSticks (table, ())) := by
  have product := memoBeta_pitmanYor_product first second firstSafe secondSafe input theta discount
    firstShape secondShape
  have bounded := Measure.Measure.ae_all_iff.mpr (fun i => by
    have supported := Analysis.Beta.law_ae_unit (sub_positive_iff.mpr discountBelowOne)
      (Measure.Stick.pitmanYor_second_positive discountNonnegative thetaAdmissible i)
    change (Measure.Stick.pitmanYorLaws theta discount i).AE Measure.Real.unitSet at supported
    rw [← product.coordinate i] at supported
    exact (Measure.Measure.AE.of_map _ _ supported).mono fun point member => member.2)
  have exhausted := Measure.Stick.weights_sum_one_pitmanYor product discountNonnegative
    discountBelowOne thetaAdmissible
  exact Measure.Measure.AE.of_map tableRaw tableRaw_measurable
    (Measure.Measure.ae_and_iff.mpr ⟨bounded, exhausted⟩)

abbrev tableCapture {context : Ctx} :
    Renaming [.arrow .nat (.real .positive)] (.arrow .nat (.real .positive) :: context)
  | _, .head => .head

/-- The table, captured from the search's context as the certified search's
argument. -/
def captureArguments {context : Ctx} :
    Substitution [.arrow .nat (.real .positive)] (.arrow .nat (.real .positive) :: context) :=
  Substitution.ofRenaming tableCapture

theorem captureArguments_admitted {context : Ctx} :
    Admitted (captureArguments (context := context)) = true := rfl

noncomputable def GoodCapturedSticks (context : Ctx) :
    Region (.arrow .nat (.real .positive) :: context) :=
  fun input => Support.GoodSticks (input.1, ())

/-- The captured table is good exactly on the search certificate's region
pulled back along the capture. -/
@[trust_claim] theorem goodCapturedSticks_pullback (context : Ctx) :
    RegionCertificate.pullback Support.searchCertificate.region captureArguments
      captureArguments_admitted = GoodCapturedSticks context :=
  funext fun input => propext <|
    RegionCertificate.pullback_at captureArguments captureArguments_admitted input (input.1, ())
      fun boundVar safe => by
        cases boundVar with
        | head => exact var_apply _ safe input
        | tail boundVar => nomatch boundVar

@[trust_claim] theorem goodCapturedSticks_measurable (context : Ctx) :
    (environment (.arrow .nat (.real .positive) :: context)).toMeasurable.Measurable
      (GoodCapturedSticks context) :=
  goodCapturedSticks_pullback context ▸ RegionCertificate.pullback_measurable
    Support.searchCertificate.measurable captureArguments captureArguments_admitted

def capturedSearch (context : Ctx) : Code (.arrow .nat (.real .positive) :: context) .prob .nat :=
  ch% promote (Code.search.rename tableCapture)

@[trust_claim] theorem capturedSearch_eq (context : Ctx) :
    capturedSearch context = Support.searchCertificate.code.subst captureArguments := by
  show Code.promote (Code.search.rename tableCapture) =
    Code.promote (Code.search.subst (Substitution.ofRenaming tableCapture))
  rw [Phrase.subst_ofRenaming]

@[trust_claim] theorem capturedSearch_safe (context : Ctx) :
    Safe (capturedSearch context) (GoodCapturedSticks context) := by
  rw [capturedSearch_eq, ← goodCapturedSticks_pullback]
  exact RegionCertificate.subst_pullback _ Support.searchCertificate.safe captureArguments
    captureArguments_admitted

@[trust_claim] theorem capturedSearch_law {context : Ctx}
    (point : (GoodCapturedSticks context).space.Carrier) :
    SFinite.ofProbability (meaningOn (capturedSearch context) (GoodCapturedSticks context)
        (capturedSearch_safe context) point) =
      meaning Code.search Code.search_safe (point.val.1, ()) := by
  have read := rename_on (Code.promote Code.search) (tableCapture (context := context))
    (fun point => point.property) Support.search_promote_safe (capturedSearch_safe context) point
  exact (congrArg SFinite.ofProbability read).trans (Support.search_promote_law _)

def memoSearch {context : Ctx} (first second : Val (.nat :: context) (.real .positive)) :
    Code context .prob .nat :=
  ch% do
    let sticks ← memoBeta first second
    capturedSearch context

@[trust_claim] theorem memoSearch_safe {context : Ctx} {region : Region context}
    (first second : Val (.nat :: context) (.real .positive))
    (firstSafe : Safe first Measure.Set.univ) (secondSafe : Safe second Measure.Set.univ)
    (theta discount : Measure.Real.Carrier) (discountNonnegative : le zero discount)
    (discountBelowOne : lt discount one) (thetaAdmissible : lt (neg discount) theta)
    (firstShape : ∀ input,
      region input → ∀ i : Nat, (meaning first firstSafe (i, input)).val = sub one discount)
    (secondShape : ∀ input,
      region input →
        ∀ i : Nat,
          (meaning second secondSafe (i, input)).val =
            add theta (mul (selection.ofRat ((i + 1 : Nat) : Rat)) discount)) :
    Safe (memoSearch first second) region := by
  have sourceSafe : Safe (memoBeta first second) region := safe_restrict (memoBeta first second)
    (fun _ _ => trivial) (memoBeta_safe first second firstSafe secondSafe)
  have shape : memoSearch first second =
      Phrase.bind (memoBeta first second) (Support.searchCertificate.code.subst captureArguments) :=
    congrArg (Phrase.bind (memoBeta first second)) (capturedSearch_eq context)
  rw [shape]
  refine RegionCertificate.bind_safe Support.searchCertificate (memoBeta first second) sourceSafe
    captureArguments captureArguments_admitted fun point => ?_
  change (SFinite.ofProbability (meaningOn (memoBeta first second) region sourceSafe point)).val.AE _
  rw [meaningOn_eq_meaning (memoBeta first second)
      (memoBeta_safe first second firstSafe secondSafe)]
  exact (memoBeta_ae_good first second firstSafe secondSafe point.val theta discount
    discountNonnegative discountBelowOne thetaAdmissible (firstShape point.val point.property)
    (secondShape point.val point.property)).mono fun table good => by
      change RegionCertificate.pullback Support.searchCertificate.region
        (captureArguments (context := context)) captureArguments_admitted (table, point.val)
      rw [goodCapturedSticks_pullback]
      exact good

abbrev ShapeContext (context : Ctx) : Ctx :=
  .arrow .nat (.real .positive) :: (.real .positive) :: context

def firstParameter (context : Ctx) : Val (.nat :: ShapeContext context) (.real .positive) :=
  ch% first, second, key ⊢ first

def secondParameter (context : Ctx) : Val (.nat :: ShapeContext context) (.real .positive) :=
  ch% first, second, key ⊢ second key

@[trust_claim] theorem firstParameter_safe (context : Ctx) :
    Safe (firstParameter context) Measure.Set.univ :=
  Safe.var _

@[trust_claim] theorem secondParameter_safe (context : Ctx) :
    Safe (secondParameter context) Measure.Set.univ :=
  Safe.app (Safe.var _) (Safe.var _)

@[trust_claim] theorem firstParameter_read {context : Ctx}
    (input : (environment (ShapeContext context)).Carrier) (i : Nat) :
    meaning (firstParameter context) (firstParameter_safe context) (i, input) = input.2.1 :=
  var_apply _ _ _

@[trust_claim] theorem secondParameter_read {context : Ctx}
    (input : (environment (ShapeContext context)).Carrier) (i : Nat) :
    meaning (secondParameter context) (secondParameter_safe context) (i, input) = input.1 i := by
  exact (app_apply (context := .nat :: ShapeContext context) (argument := .nat)
      (result := (.real .positive)) (.var (.tail .head)) (.var .head) (secondParameter_safe context)
      (Safe.var _) (Safe.var _) (i, input)).trans
    (by
      rw [var_apply, var_apply]
      rfl)

def PitmanYorShapes (context : Ctx) (theta discount : Measure.Real.Carrier) :
    Region (ShapeContext context) :=
  fun input =>
    input.2.1.val = sub one discount ∧
      ∀ i : Nat, (input.1 i).val = add theta (mul (selection.ofRat ((i + 1 : Nat) : Rat)) discount)

def pitmanYorTable (context : Ctx) :
    Code (ShapeContext context) .prob (.arrow .nat (.real .positive)) :=
  ch% memoBeta (firstParameter context) (secondParameter context)

def pitmanYorSearch (context : Ctx) : Code (ShapeContext context) .prob .nat :=
  ch% memoSearch (firstParameter context) (secondParameter context)

@[trust_claim] theorem pitmanYorTable_safe (context : Ctx) :
    Safe (pitmanYorTable context) Measure.Set.univ :=
  memoBeta_safe _ _ (firstParameter_safe context) (secondParameter_safe context)

@[trust_claim] theorem pitmanYorTable_ae_good {context : Ctx}
    (theta discount : Measure.Real.Carrier) (discountNonnegative : le zero discount)
    (discountBelowOne : lt discount one) (thetaAdmissible : lt (neg discount) theta)
    (input : (environment (ShapeContext context)).Carrier)
    (shapes : PitmanYorShapes context theta discount input) :
    (SFinite.ofProbability
        (meaning (pitmanYorTable context) (pitmanYorTable_safe context) input)).val.AE
      (fun table => Support.GoodSticks (table, ())) :=
  memoBeta_ae_good _ _ (firstParameter_safe context) (secondParameter_safe context) input theta
    discount discountNonnegative discountBelowOne thetaAdmissible
    (fun i => (congrArg Subtype.val (firstParameter_read input i)).trans shapes.1)
    (fun i => (congrArg Subtype.val (secondParameter_read input i)).trans (shapes.2 i))

@[trust_claim] theorem pitmanYorSearch_safe (context : Ctx) (theta discount : Measure.Real.Carrier)
    (discountNonnegative : le zero discount) (discountBelowOne : lt discount one)
    (thetaAdmissible : lt (neg discount) theta) :
    Safe (pitmanYorSearch context) (PitmanYorShapes context theta discount) :=
  memoSearch_safe _ _ (firstParameter_safe context) (secondParameter_safe context) theta discount
    discountNonnegative discountBelowOne thetaAdmissible
    (fun input shapes i => (congrArg Subtype.val (firstParameter_read input i)).trans shapes.1)
    (fun input shapes i => (congrArg Subtype.val (secondParameter_read input i)).trans (shapes.2 i))

noncomputable def pitmanYorInput {context : Ctx} (ambient : (environment context).Carrier)
    (theta discount : Measure.Real.Carrier) (discountNonnegative : le zero discount)
    (discountBelowOne : lt discount one) (thetaAdmissible : lt (neg discount) theta) :
    (environment (ShapeContext context)).Carrier :=
  (ofAtomic (.memo .nat (.real .positive)) (fun i : Nat =>
      ⟨add theta (mul (selection.ofRat ((i + 1 : Nat) : Rat)) discount),
        Measure.Stick.pitmanYor_second_positive discountNonnegative thetaAdmissible i⟩),
    ⟨sub one discount, sub_positive_iff.mpr discountBelowOne⟩, ambient)

@[trust_claim] theorem pitmanYorInput_shapes {context : Ctx}
    (ambient : (environment context).Carrier) (theta discount : Measure.Real.Carrier)
    (discountNonnegative : le zero discount) (discountBelowOne : lt discount one)
    (thetaAdmissible : lt (neg discount) theta) :
    PitmanYorShapes context theta discount
      (pitmanYorInput ambient theta discount discountNonnegative discountBelowOne
        thetaAdmissible) :=
  ⟨rfl, fun _ => rfl⟩

end RePPL.Distributions.Stick.Memo
