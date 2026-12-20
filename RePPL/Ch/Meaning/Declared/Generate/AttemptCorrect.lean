module

public import RePPL.Ch.Meaning.Declared.Generate.AttemptLaw
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Declared.Generate.AttemptCorrect

open Probability Probability.QuasiBorel Meaning.Safe.Meaning Meaning.Safe.Promote Meaning.Safe.Equations Meaning.Space.Types

variable {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children}
  {seed : Syntax.Type.Ty} {source : Syntax.Core.Ctx}

def GrowthAgrees
    (attempt : Surface.Derived.Declared.Attempt.AttemptGrowth children fields seed source)
    (grow : Surface.Derived.Declared.Generate.Growth children fields seed source)
    (attemptSafe : AttemptSafe.AttemptGrowthSafe attempt) (growSafe : Safe.GrowthSafe grow) :
    Prop :=
  ∀ {context : Syntax.Core.Ctx} (mapping : Syntax.Binding.Renaming source context) (sort : Nat)
    (initial : Syntax.Core.Val context seed) (initialSafe : Safe initial Measure.Set.univ)
    (input : (environment context).Carrier),
    meaning (Surface.Derived.Declared.Attempt.accepted (attempt mapping sort initial))
        (AttemptSafe.accepted_safe (attemptSafe mapping sort initial initialSafe)) input =
      meaning (grow mapping sort initial) (growSafe mapping sort initial initialSafe) input

@[trust_claim] theorem attemptChildren_correct
    (attempt : Surface.Derived.Declared.Attempt.AttemptGrowth children fields seed source)
    (grow : Surface.Derived.Declared.Generate.Growth children fields seed source)
    (attemptSafe : AttemptSafe.AttemptGrowthSafe attempt) (growSafe : Safe.GrowthSafe grow)
    (agrees : GrowthAgrees attempt grow attemptSafe growSafe) :
    (first : Nat) →
      (rest : List Nat) →
      {context : Syntax.Core.Ctx} →
      (mapping : Syntax.Binding.Renaming source context) →
      (value : Syntax.Core.Val context (Syntax.Type.Ty.children (fun _ => seed) first rest)) →
      (valueSafe : Safe value Measure.Set.univ) →
      (input : (environment context).Carrier) →
      meaning
          (Surface.Derived.Declared.Attempt.accepted
            (Surface.Derived.Declared.Attempt.attemptChildren attempt first rest mapping value))
          (AttemptSafe.accepted_safe (AttemptSafe.attemptChildren_safe attempt attemptSafe first
            rest mapping value valueSafe))
          input =
        meaning (Surface.Derived.Declared.Generate.growChildren grow first rest mapping value)
          (Safe.growChildren_safe grow growSafe first rest mapping value valueSafe) input
  | first, [], _, mapping, value, valueSafe, input => agrees mapping first value valueSafe input
  | first, next :: rest, context, mapping, value, valueSafe, input => by
      have tailSafe := Safe.projectSecond
        (Safe.rename value (Syntax.Binding.Renaming.weaken (.data children fields first)) valueSafe)
      refine AttemptLaw.accepted_bind_correct _ _ _ _
        (attemptSafe mapping first _ (Safe.projectFirst valueSafe))
        (AttemptSafe.optionBind_safe
          (AttemptSafe.attemptChildren_safe attempt attemptSafe next rest _ _ tailSafe)
          (Safe.ret (Safe.inr (Safe.pair (Safe.var _) (Safe.var _)))))
        (growSafe mapping first _ (Safe.projectFirst valueSafe))
        (Safe.bind (Safe.growChildren_safe grow growSafe next rest _ _ tailSafe)
          (Safe.lift (Safe.ret (Safe.pair (Safe.var _) (Safe.var _)))))
        input (agrees mapping first _ (Safe.projectFirst valueSafe) input) ?_
      intro firstValue
      refine AttemptLaw.accepted_bind_correct _ _ _ _
        (AttemptSafe.attemptChildren_safe attempt attemptSafe next rest _ _ tailSafe)
        (Safe.ret (Safe.inr (Safe.pair (Safe.var _) (Safe.var _))))
        (Safe.growChildren_safe grow growSafe next rest _ _ tailSafe)
        (Safe.lift (Safe.ret (Safe.pair (Safe.var _) (Safe.var _)))) (firstValue, input)
        (attemptChildren_correct attempt grow attemptSafe growSafe agrees next rest _ _ tailSafe
          (firstValue, input))
        ?_
      intro restValue
      exact AttemptLaw.accepted_some
        (context := Syntax.Type.Ty.children (.data children fields) next rest ::
          .data children fields first ::
          context)
        _ (Safe.pair (Safe.var _) (Safe.var _)) (restValue, firstValue, input)

@[trust_claim] theorem attemptPart_correct
    (attempt : Surface.Derived.Declared.Attempt.AttemptGrowth children fields seed source)
    (grow : Surface.Derived.Declared.Generate.Growth children fields seed source)
    (attemptSafe : AttemptSafe.AttemptGrowthSafe attempt) (growSafe : Safe.GrowthSafe grow)
    (agrees : GrowthAgrees attempt grow attemptSafe growSafe) (field : Syntax.Type.Ty) :
    (kids : List Nat) →
      {context : Syntax.Core.Ctx} →
      (mapping : Syntax.Binding.Renaming source context) →
      (value : Syntax.Core.Val context (Syntax.Type.Ty.part (fun _ => seed) kids field)) →
      (valueSafe : Safe value Measure.Set.univ) →
      (input : (environment context).Carrier) →
      meaning
          (Surface.Derived.Declared.Attempt.accepted
            (Surface.Derived.Declared.Attempt.attemptPart attempt field kids mapping value))
          (AttemptSafe.accepted_safe
            (AttemptSafe.attemptPart_safe attempt attemptSafe field kids mapping value valueSafe))
          input =
        meaning (Surface.Derived.Declared.Generate.growPart grow field kids mapping value)
          (Safe.growPart_safe grow growSafe field kids mapping value valueSafe) input
  | [], _, _, value, valueSafe, input => AttemptLaw.accepted_some value valueSafe input
  | first :: rest, context, mapping, value, valueSafe, input => by
      have bodySafe := Safe.pair
        (Safe.projectFirst (Safe.rename value
          (Syntax.Binding.Renaming.weaken
            (Syntax.Type.Ty.children (.data children fields) first rest))
          valueSafe))
        (Safe.var .head)
      refine AttemptLaw.accepted_bind_correct _ _ _ _
        (AttemptSafe.attemptChildren_safe attempt attemptSafe first rest mapping _
          (Safe.projectSecond valueSafe))
        (Safe.ret (Safe.inr bodySafe))
        (Safe.growChildren_safe grow growSafe first rest mapping _ (Safe.projectSecond valueSafe))
        (Safe.lift (Safe.ret bodySafe)) input
        (attemptChildren_correct attempt grow attemptSafe growSafe agrees first rest mapping _
          (Safe.projectSecond valueSafe) input)
        ?_
      intro childValues
      exact AttemptLaw.accepted_some
        (context := Syntax.Type.Ty.children (.data children fields) first rest :: context) _
        bodySafe (childValues, input)

@[trust_claim] theorem attemptLayer_correct
    (attempt : Surface.Derived.Declared.Attempt.AttemptGrowth children fields seed source)
    (grow : Surface.Derived.Declared.Generate.Growth children fields seed source)
    (attemptSafe : AttemptSafe.AttemptGrowthSafe attempt) (growSafe : Safe.GrowthSafe grow)
    (agrees : GrowthAgrees attempt grow attemptSafe growSafe) :
    {ctors : List (List Nat)} →
      (list : Syntax.Type.FieldList ctors) →
      {context : Syntax.Core.Ctx} →
      (mapping : Syntax.Binding.Renaming source context) →
      (value : Syntax.Core.Val context (Syntax.Type.Ty.sumOf (list.parts (fun _ => seed)))) →
      (valueSafe : Safe value Measure.Set.univ) →
      (input : (environment context).Carrier) →
      meaning
          (Surface.Derived.Declared.Attempt.accepted
            (Surface.Derived.Declared.Attempt.attemptLayer attempt list mapping value))
          (AttemptSafe.accepted_safe
            (AttemptSafe.attemptLayer_safe attempt attemptSafe list mapping value valueSafe))
          input =
        meaning (Surface.Derived.Declared.Generate.growLayer grow list mapping value)
          (Safe.growLayer_safe grow growSafe list mapping value valueSafe) input
  | _, .nil, _, _, _, _, input =>
      (AttemptLaw.accepted_none _ input).trans (fail_apply Safe.failOn input).symm
  | _, .cons field .nil, _, mapping, value, valueSafe, input =>
      attemptPart_correct attempt grow attemptSafe growSafe agrees field _ mapping value valueSafe
        input
  | kids :: _, .cons field (.cons next rest), context, mapping, value, valueSafe, input => by
      refine AttemptLaw.accepted_cases_correct value valueSafe _ _ _ _
        (AttemptSafe.optionBind_safe
          (AttemptSafe.attemptPart_safe attempt attemptSafe field _ _ _ (Safe.var _))
          (Safe.ret (Safe.inr (Safe.inl (Safe.var _)))))
        (AttemptSafe.optionBind_safe
          (AttemptSafe.attemptLayer_safe attempt attemptSafe (.cons next rest) _ _ (Safe.var _))
          (Safe.ret (Safe.inr (Safe.inr (Safe.var _)))))
        (Safe.bind (Safe.growPart_safe grow growSafe field _ _ _ (Safe.var _))
          (Safe.lift (Safe.ret (Safe.inl (Safe.var _)))))
        (Safe.bind (Safe.growLayer_safe grow growSafe (.cons next rest) _ _ (Safe.var _))
          (Safe.lift (Safe.ret (Safe.inr (Safe.var _)))))
        input ?_ ?_
      · intro partValue
        refine AttemptLaw.accepted_bind_correct
          (context := Syntax.Type.Ty.part (fun _ => seed) kids field :: context) _ _ _ _
          (AttemptSafe.attemptPart_safe attempt attemptSafe field _ _ _ (Safe.var _))
          (Safe.ret (Safe.inr (Safe.inl (Safe.var _))))
          (Safe.growPart_safe grow growSafe field _ _ _ (Safe.var _))
          (Safe.lift (Safe.ret (Safe.inl (Safe.var _)))) (partValue, input)
          (attemptPart_correct attempt grow attemptSafe growSafe agrees field kids
            (context := Syntax.Type.Ty.part (fun _ => seed) kids field :: context) _ _ (Safe.var _)
            (partValue, input))
          ?_
        intro generated
        exact AttemptLaw.accepted_some
          (context := Syntax.Type.Ty.part (.data children fields) kids field ::
            Syntax.Type.Ty.part (fun _ => seed) kids field ::
            context)
          _ (Safe.inl (Safe.var _)) (generated, partValue, input)
      · intro restValue
        refine AttemptLaw.accepted_bind_correct
          (context := Syntax.Type.Ty.sumOf
              ((Syntax.Type.FieldList.cons next rest).parts (fun _ => seed)) :: context)
          _ _ _ _
          (AttemptSafe.attemptLayer_safe attempt attemptSafe (.cons next rest) _ _ (Safe.var _))
          (Safe.ret (Safe.inr (Safe.inr (Safe.var _))))
          (Safe.growLayer_safe grow growSafe (.cons next rest) _ _ (Safe.var _))
          (Safe.lift (Safe.ret (Safe.inr (Safe.var _)))) (restValue, input)
          (attemptLayer_correct attempt grow attemptSafe growSafe agrees (.cons next rest)
            (context := Syntax.Type.Ty.sumOf
                ((Syntax.Type.FieldList.cons next rest).parts (fun _ => seed)) :: context)
            _ _ (Safe.var _) (restValue, input))
          ?_
        intro generated
        exact AttemptLaw.accepted_some
          (context := Syntax.Type.Ty.sumOf
              ((Syntax.Type.FieldList.cons next rest).parts (.data children fields)) ::
            Syntax.Type.Ty.sumOf ((Syntax.Type.FieldList.cons next rest).parts (fun _ => seed)) ::
            context)
          _ (Safe.inr (Safe.var _)) (generated, restValue, input)

@[trust_claim] theorem attemptWithin_correct :
    (fuel : Nat) →
      {context : Syntax.Core.Ctx} →
      (coalgebra : Surface.Derived.Declared.Attempt.AttemptCoalgebra fields seed context) →
      (coalgebraSafe : ∀ sort, Safe (coalgebra sort) Measure.Set.univ) →
      (sort : Nat) →
      (initial : Syntax.Core.Val context seed) →
      (initialSafe : Safe initial Measure.Set.univ) →
      (input : (environment context).Carrier) →
      meaning
          (Surface.Derived.Declared.Attempt.accepted
            (Surface.Derived.Declared.Attempt.attemptWithin fuel coalgebra sort initial))
          (AttemptSafe.accepted_safe
            (AttemptSafe.attemptWithin_safe fuel coalgebra coalgebraSafe sort initial initialSafe))
          input =
        meaning
          (Surface.Derived.Declared.Generate.generateWithin fuel coalgebra.accepted sort initial)
          (Safe.generateWithin_safe fuel coalgebra.accepted
            (fun sort => AttemptSafe.accepted_safe (coalgebraSafe sort)) sort initial initialSafe)
          input
  | 0, _, _, _, _, _, _, input =>
      (AttemptLaw.accepted_none _ input).trans (fail_apply Safe.failOn input).symm
  | fuel + 1, context, coalgebra, coalgebraSafe, sort, initial, initialSafe, input => by
      let attempt : Surface.Derived.Declared.Attempt.AttemptGrowth children fields seed
          context := fun mapping child value =>
            Surface.Derived.Declared.Attempt.attemptWithin fuel (coalgebra.rename mapping) child
              value
      let grow : Surface.Derived.Declared.Generate.Growth children fields seed
          context := fun mapping child value =>
            Surface.Derived.Declared.Generate.generateWithin fuel
              (coalgebra.accepted.rename mapping) child value
      have attemptSafe : AttemptSafe.AttemptGrowthSafe
          attempt := fun mapping child value valueSafe =>
            AttemptSafe.attemptWithin_safe fuel (coalgebra.rename mapping)
              (fun sort =>
                Safe.rename _ (Syntax.Binding.Renaming.lift mapping) (coalgebraSafe sort))
              child value valueSafe
      have growSafe : Safe.GrowthSafe grow := fun mapping child value valueSafe =>
        Safe.generateWithin_safe fuel (coalgebra.accepted.rename mapping)
          (fun sort =>
            Safe.rename _ (Syntax.Binding.Renaming.lift mapping)
              (AttemptSafe.accepted_safe (coalgebraSafe sort)))
          child value valueSafe
      have agrees : GrowthAgrees attempt grow attemptSafe growSafe := by
        intro target mapping child value valueSafe point
        simpa only [attempt, grow,
          Surface.Derived.Declared.Attempt.AttemptCoalgebra.accepted_rename] using attemptWithin_correct
          fuel (coalgebra.rename mapping)
          (fun sort => Safe.rename _ (Syntax.Binding.Renaming.lift mapping) (coalgebraSafe sort))
          child value valueSafe point
      refine AttemptLaw.accepted_bind_correct _ _ _ _
        (Safe.subst (coalgebra sort) _ (single_images initial initialSafe) (coalgebraSafe sort))
        (AttemptSafe.optionBind_safe
          (AttemptSafe.attemptLayer_safe attempt attemptSafe (fields.at sort) _ _ (Safe.var _))
          (Safe.ret (Safe.inr (Safe.roll (Safe.var _)))))
        (Safe.subst (coalgebra.accepted sort) _ (single_images initial initialSafe)
          (AttemptSafe.accepted_safe (coalgebraSafe sort)))
        (Safe.bind (Safe.growLayer_safe grow growSafe (fields.at sort) _ _ (Safe.var _))
          (Safe.lift (Safe.ret (Safe.roll (Safe.var _)))))
        input rfl ?_
      intro layerValue
      refine AttemptLaw.accepted_bind_correct
        (context := fields.layerOver (fun _ => seed) sort :: context) _ _ _ _
        (AttemptSafe.attemptLayer_safe attempt attemptSafe (fields.at sort) _ _ (Safe.var _))
        (Safe.ret (Safe.inr (Safe.roll (Safe.var _))))
        (Safe.growLayer_safe grow growSafe (fields.at sort) _ _ (Safe.var _))
        (Safe.lift (Safe.ret (Safe.roll (Safe.var _)))) (layerValue, input)
        (attemptLayer_correct attempt grow attemptSafe growSafe agrees (fields.at sort)
          (context := fields.layerOver (fun _ => seed) sort :: context) _ _ (Safe.var _)
          (layerValue, input))
        ?_
      intro generated
      exact AttemptLaw.accepted_some
        (context := fields.layerOver (.data children fields) sort ::
          fields.layerOver (fun _ => seed) sort ::
          context)
        _ (Safe.roll (Safe.var _)) (generated, layerValue, input)

end RePPL.Ch.Meaning.Declared.Generate.AttemptCorrect
