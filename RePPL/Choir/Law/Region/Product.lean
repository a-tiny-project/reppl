module

public import RePPL.Choir.Law.Region.Basic
public import RePPL.Choir.Law.Region.Generated
public import RePPL.Ch.Meaning.Safe.Values
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Region

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Space.Tensor RePPL.Ch.Meaning.Space RePPL.Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel

private theorem _root_.RePPL.Choir.Dialect.Region.finite_fold {ι : Type} (mass : ι → Real.NNReal) :
    (entries : List ι) →
      Real.ENNReal.finite (entries.foldr (fun index total => Real.NNReal.mul (mass index) total)
          (Real.NNReal.ofRat 1 (by decide))) =
        entries.foldr (fun index total => Real.ENNReal.mul (Real.ENNReal.finite (mass index)) total)
          Real.ENNReal.one
  | [] => congrArg Real.ENNReal.finite Real.NNReal.ofRat_one
  | head :: rest => by
      show Real.ENNReal.mul (Real.ENNReal.finite (mass head))
          (Real.ENNReal.finite (rest.foldr _ _)) = _
      rw [finite_fold mass rest]
      rfl

/-- A product reduction read as an extended weight is the product of the
entries' weights. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.finite_reduce_prod {shape : Shape}
    (tensor : Shape.Index shape → Real.NNReal) :
    Real.ENNReal.finite
        (Carrier.Base.base.reduce (shape := shape) .prod (.real .nonneg rfl) tensor) =
      Shape.fold Real.ENNReal.mul Real.ENNReal.one fun index =>
        Real.ENNReal.finite (tensor index) :=
  Dialect.Region.finite_fold tensor (Shape.enumerate shape)

/-- The generated mass at one map lane reads the original body's mass at
that lane's input. All readings may carry higher-order environment values. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.product_entry {context : Ctx}
    {shape : Shape} {argument result : Ty} (values : Val context (.tensor shape argument))
    (built : Dialect.Region.Built (argument :: context) result)
    (valuesSafe : Safe values Measure.Set.univ) (bodyMass : Safe built.1 Measure.Set.univ) :
    ∃ laneSafe : Safe
      ((built.1.rename (Renaming.lift (Renaming.weaken (.index shape)))).instantiate
        (Phrase.tensorIndex (values.weaken (.index shape)) (.var .head))) Measure.Set.univ,
      ∀ (index : Shape.Index shape) (input : (environment context).Carrier),
        Meaning.meaning
            ((built.1.rename (Renaming.lift (Renaming.weaken (.index shape)))).instantiate
              (Phrase.tensorIndex (values.weaken (.index shape)) (.var .head)))
            laneSafe (index, input) =
          Meaning.meaning built.1 bodyMass
            (Meaning.meaning values valuesSafe input index, input) := by
  have valuesRenamed := rename values (Renaming.weaken (.index shape)) valuesSafe
  have entrySafe : Safe (Phrase.tensorIndex (values.weaken (.index shape)) (.var .head))
      Measure.Set.univ := Safe.tensorIndex valuesRenamed (Safe.var _)
  have renamedMass := rename built.1 (Renaming.lift (Renaming.weaken (.index shape))) bodyMass
  have extendedMass : Safe (built.1.rename (Renaming.lift (Renaming.weaken (.index shape))))
      (Region.extend (Measure.Set.univ : Region (.index shape :: context)) argument) :=
    safe_restrict _ (fun _ _ => trivial) renamedMass
  obtain ⟨laneSafe, substituted⟩ := Region.instantiate_safe _ _ entrySafe extendedMass
  refine ⟨laneSafe, fun index input => ?_⟩
  have looked : Meaning.meaning (Phrase.tensorIndex (values.weaken (.index shape)) (.var .head))
        entrySafe (index, input) = Meaning.meaning values valuesSafe input index := by
    rw [Rules.tensorIndex_apply _ _ entrySafe valuesRenamed (Safe.var _), Values.var_apply]
    exact congrArg (fun tensor : (space (.tensor shape argument)).Carrier => tensor index)
      (Meaning.rename_at values valuesSafe (Renaming.weaken (.index shape)) valuesRenamed
        (index, input) input (fun _ => rfl))
  rw [Meaning.meaning_eq_comp]
  refine (substituted (Region.everywhere (.index shape :: context) (index, input))).trans ?_
  refine (Meaning.meaningOn_eq_meaning _ renamedMass extendedMass _).trans ?_
  refine (Meaning.rename_at built.1 bodyMass (Renaming.lift (Renaming.weaken (.index shape)))
      renamedMass _
      (Meaning.meaning (Phrase.tensorIndex (values.weaken (.index shape)) (.var .head)) entrySafe
          (index, input),
        input)
      (fun boundVar => by
        cases boundVar with
        | head => rw [Meaning.meaning_eq_comp]; rfl
        | tail => rfl)).trans ?_
  exact congrArg (fun value => Meaning.meaning built.1 bodyMass (value, input)) looked

/-- A map's generated mass reads its outer factor times the product of lane
masses. The empty shaped product has factor one. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.product_mass {context : Ctx}
    {shape : Shape} {argument result : Ty} (values : Val context (.tensor shape argument))
    (outer : Val context (.real .nonneg))
    (built : Dialect.Region.Built (argument :: context) result)
    (valuesSafe : Safe values Measure.Set.univ) (outerSafe : Safe outer Measure.Set.univ)
    (bodyMass : Safe built.1 Measure.Set.univ)
    (massSafe : Safe (Dialect.Region.product values outer built).1 Measure.Set.univ)
    (input : (environment context).Carrier) :
    Real.ENNReal.finite
        (Meaning.meaning (Dialect.Region.product values outer built).1 massSafe input) =
      Real.ENNReal.mul (Real.ENNReal.finite (Meaning.meaning outer outerSafe input))
        (Shape.fold Real.ENNReal.mul Real.ENNReal.one fun index =>
          Real.ENNReal.finite (Meaning.meaning built.1 bodyMass
            (Meaning.meaning values valuesSafe input index, input))) := by
  obtain ⟨laneSafe, entry⟩ := Dialect.Region.product_entry values built valuesSafe bodyMass
  have weightsSafe := tabulate laneSafe
  have reductionSafe : Safe
      (Phrase.reduce .prod (.real .nonneg rfl)
        (Phrase.tabulate
          ((built.1.rename (Renaming.lift (Renaming.weaken (.index shape)))).instantiate
            (Phrase.tensorIndex (values.weaken (.index shape)) (.var .head)))))
      Measure.Set.univ := Safe.reduce _ _ weightsSafe
  erw [Values.binary_apply (.mul (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl) _ _ massSafe outerSafe reductionSafe input]
  change Real.ENNReal.finite (Real.NNReal.mul (Meaning.meaning outer outerSafe input)
    (Meaning.meaning
      (Phrase.reduce .prod (.real .nonneg rfl) (Phrase.tabulate
        ((built.1.rename (Renaming.lift (Renaming.weaken (.index shape)))).instantiate
          (Phrase.tensorIndex (values.weaken (.index shape)) (.var .head))))) reductionSafe input)) = _
  erw [← Real.ENNReal.finite_mul_finite]
  rw [Values.reduce_apply .prod (.real .nonneg rfl) _ reductionSafe weightsSafe input]
  change Real.ENNReal.mul (Real.ENNReal.finite (Meaning.meaning outer outerSafe input))
    (Real.ENNReal.finite (Carrier.Base.base.reduce (shape := shape) .prod (.real .nonneg rfl) fun index =>
      Meaning.meaning (Phrase.tabulate
        ((built.1.rename (Renaming.lift (Renaming.weaken (.index shape)))).instantiate
          (Phrase.tensorIndex (values.weaken (.index shape)) (.var .head)))) weightsSafe input index)) = _
  erw [Dialect.Region.finite_reduce_prod]
  apply congrArg (fun tensor =>
    Real.ENNReal.mul (Real.ENNReal.finite (Meaning.meaning outer outerSafe input))
      (Shape.fold Real.ENNReal.mul Real.ENNReal.one tensor))
  funext index
  exact congrArg Real.ENNReal.finite
    ((Values.tabulate_apply _ weightsSafe laneSafe input index).trans (entry index input))

/-- A map under an outer density answers the product of its lane laws,
including every zero extent and every zero outer or lane mass. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.answers_vmap {context : Ctx}
    {shape : Shape} {argument result : Ty} {grade : Grade}
    (values : Val context (.tensor shape argument)) (body : Code (argument :: context) grade result)
    (density : Val (.tensor shape result :: context) (.real .nonneg))
    (outer : Val context (.real .nonneg)) (found : Dialect.Region.ignored density = some outer)
    (built : Dialect.Region.Built (argument :: context) result)
    (valuesAllowed : Dialect.Region.suspends values = false)
    (bodyAllowed : Dialect.Region.supported body = true)
    (bodyAnswers : Dialect.Region.Answers body Dialect.Region.one built) :
    Dialect.Region.Answers (Phrase.vmap values body) density
      (Dialect.Region.product values outer built) := by
  have outerSafe := of_pure (Dialect.Region.ignored_pure found) Measure.Set.univ
  have weakened := Dialect.Region.ignored_weaken found
  subst density
  have valuesSafe := Dialect.Region.value_safe values valuesAllowed Measure.Set.univ
  have bodySafe := Dialect.Region.code_safe body bodyAllowed Measure.Set.univ
  have sourceSafe : Safe (Phrase.vmap values body) Measure.Set.univ :=
    Safe.vmap valuesSafe (safe_restrict body (fun _ _ => trivial) bodySafe)
  obtain ⟨bodyMass, bodySampler, bodyLaw⟩ := bodyAnswers Measure.Set.univ bodySafe ((Safe.literal _ _))
  obtain ⟨laneSafe, entry⟩ := Dialect.Region.product_entry values built valuesSafe bodyMass
  have weightsSafe := tabulate laneSafe
  have massSafe : Safe (Dialect.Region.product values outer built).1 Measure.Set.univ :=
    Safe.binary _ outerSafe (Safe.reduce _ _ weightsSafe)
  have samplerSafe : Safe (Dialect.Region.product values outer built).2 Measure.Set.univ :=
    Safe.vmap valuesSafe (safe_restrict built.2 (fun _ _ => trivial) bodySampler)
  have densityGlobal := rename outer (Renaming.weaken (.tensor shape result)) outerSafe
  have densityExtended : Safe (outer.weaken (.tensor shape result))
      (Region.extend (Measure.Set.univ : Region context) (.tensor shape result)) :=
    safe_restrict _ (fun _ _ => trivial) densityGlobal
  refine Dialect.Region.Answers.of_everywhere _ _ _ sourceSafe densityExtended massSafe samplerSafe
    fun input => ?_
  have lanes : ∀ value,
      Laws.embed grade (space result) (Meaning.meaning body bodySafe (value, input)) =
        SFinite.scale (space result)
          (Real.ENNReal.finite (Meaning.meaning built.1 bodyMass (value, input)),
            Laws.embed .prob (space result)
              (Meaning.meaning built.2 bodySampler (value, input))) := by
    intro value
    have law := bodyLaw (Region.everywhere (argument :: context) (value, input))
    erw [Dialect.Region.densityAt_one, SFinite.weight_one] at law
    simp only [Meaning.meaning_eq_comp]
    exact law
  have sourceLaw : Laws.embed grade (space (.tensor shape result))
        (Meaning.meaning (Phrase.vmap values body) sourceSafe input) =
      SFinite.map (ofEntries shape result)
        (Laws.product .sfin shape
          (fun index =>
            Hom.comp (Laws.embed grade (space result))
              (vmapFactor (Meaning.meaning values valuesSafe) (Meaning.meaning body bodySafe)
                index))
          input) :=
    (congrArg (Laws.embed grade (space (.tensor shape result)))
        (Values.vmap_apply values body sourceSafe valuesSafe bodySafe input)).trans
      ((Laws.embed_map grade (ofEntries shape result)
          (Laws.product grade shape
            (vmapFactor (Meaning.meaning values valuesSafe) (Meaning.meaning body bodySafe))
            input)).trans
        (congrArg (SFinite.map (ofEntries shape result)).toFun
          (Laws.embed_product grade shape _ input)))
  have samplerLaw : Laws.embed .prob (space (.tensor shape result))
        (Meaning.meaning (Dialect.Region.product values outer built).2 samplerSafe input) =
      SFinite.map (ofEntries shape result)
        (Laws.product .sfin shape
          (fun index =>
            Hom.comp (Laws.embed .prob (space result))
              (vmapFactor (Meaning.meaning values valuesSafe) (Meaning.meaning built.2 bodySampler)
                index))
          input) :=
    (congrArg (Laws.embed .prob (space (.tensor shape result)))
        (Values.vmap_apply values built.2 samplerSafe valuesSafe bodySampler input)).trans
      ((Laws.embed_map .prob (ofEntries shape result)
          (Laws.product .prob shape
            (vmapFactor (Meaning.meaning values valuesSafe) (Meaning.meaning built.2 bodySampler))
            input)).trans
        (congrArg (SFinite.map (ofEntries shape result)).toFun
          (Laws.embed_product .prob shape _ input)))
  have scaled := Laws.product_scale shape
    (fun index =>
      Hom.comp (Laws.embed grade (space result))
        (vmapFactor (Meaning.meaning values valuesSafe) (Meaning.meaning body bodySafe) index))
    (fun index =>
      Hom.comp (Laws.embed .prob (space result))
        (vmapFactor (Meaning.meaning values valuesSafe) (Meaning.meaning built.2 bodySampler)
          index))
    (fun index =>
      Real.ENNReal.finite
        (Meaning.meaning built.1 bodyMass (Meaning.meaning values valuesSafe input index, input)))
    input (fun index => lanes (Meaning.meaning values valuesSafe input index))
  have mass :=
    Dialect.Region.product_mass values outer built valuesSafe outerSafe bodyMass massSafe input
  erw [Dialect.Region.densityAt_weaken outer Measure.Set.univ outerSafe densityExtended
    (Region.everywhere context input), SFinite.weight_const,
    sourceLaw, scaled, SFinite.scale_natural, SFinite.scale_scale, samplerLaw, mass]
  conv => rhs; rw [Meaning.meaning_eq_comp outer outerSafe]
  rfl

end RePPL.Choir.Region
