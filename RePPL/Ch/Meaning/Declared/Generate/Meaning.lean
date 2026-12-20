module

public import RePPL.Ch.Meaning.Declared.Generate.Semantic
public import RePPL.Ch.Meaning.Safe.Promote
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Declared.Generate.Meaning

open Probability Probability.QuasiBorel Meaning.Fold.Laws Meaning.Safe.Rules Meaning.Space.Operations Meaning.Safe Meaning.Safe.Meaning Meaning.Safe.Promote Meaning.Space.Types Meaning.Safe.Values SFinite

variable {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children}
  {seed : Syntax.Type.Ty} {source : Syntax.Core.Ctx}

@[trust_claim] theorem pair_reads {context : Syntax.Core.Ctx} {first second : Syntax.Type.Ty}
    (left : Syntax.Core.Val context first) (right : Syntax.Core.Val context second)
    (leftSafe : Safe left Measure.Set.univ) (rightSafe : Safe right Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (.pair left right) (Safe.pair leftSafe rightSafe) input =
      (meaning left leftSafe input, meaning right rightSafe input) := by
  simp only [meaning_apply]
  exact pairOn_apply left right _ leftSafe rightSafe _

@[trust_claim] theorem first_reads {context : Syntax.Core.Ctx} {first second : Syntax.Type.Ty}
    (value : Syntax.Core.Val context (.product first second)) (safe : Safe value Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (.projectFirst value) (Safe.projectFirst safe) input =
      (meaning value safe input).1 := by
  simp only [meaning_apply]
  exact projectFirstOn_apply value _ safe _

@[trust_claim] theorem second_reads {context : Syntax.Core.Ctx} {first second : Syntax.Type.Ty}
    (value : Syntax.Core.Val context (.product first second)) (safe : Safe value Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (.projectSecond value) (Safe.projectSecond safe) input =
      (meaning value safe input).2 := by
  simp only [meaning_apply]
  exact projectSecondOn_apply value _ safe _

@[trust_claim] theorem weaken_reads {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    (value : Syntax.Core.Val context result) (safe : Safe value Measure.Set.univ)
    (bound : Syntax.Type.Ty) (input : (environment context).Carrier)
    (binding : (space bound).Carrier) :
    meaning (value.weaken bound) (Safe.rename value (Syntax.Binding.Renaming.weaken bound) safe)
        (binding, input) = meaning value safe input :=
  rename_at value safe (Syntax.Binding.Renaming.weaken bound) _ _ input (fun _ => rfl)

def Matches {target : Syntax.Core.Ctx} (mapping : Syntax.Binding.Renaming source target)
    (original : (environment source).Carrier) (input : (environment target).Carrier) : Prop :=
  ∀ {type : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source type),
    lookup (mapping boundVar) input = lookup boundVar original

@[trust_claim] theorem Matches.weaken {target : Syntax.Core.Ctx}
    {mapping : Syntax.Binding.Renaming source target} {original : (environment source).Carrier}
    {input : (environment target).Carrier} (agrees : Matches mapping original input)
    (bound : Syntax.Type.Ty) (binding : (space bound).Carrier) :
    Matches (Syntax.Binding.Renaming.comp mapping (Syntax.Binding.Renaming.weaken bound)) original
      (binding, input) :=
  fun boundVar => agrees boundVar

def GrowthReads (grow : Surface.Derived.Declared.Generate.Growth children fields seed source)
    (growSafe : Safe.GrowthSafe grow)
    (family : FamilyHom (Semantic.Input seed) (Semantic.Output fields))
    (original : (environment source).Carrier) : Prop :=
  ∀ {context : Syntax.Core.Ctx} (mapping : Syntax.Binding.Renaming source context) (sort : Nat)
    (initial : Syntax.Core.Val context seed) (initialSafe : Safe initial Measure.Set.univ)
    (input : (environment context).Carrier),
    Matches mapping original input →
      meaning (grow mapping sort initial) (growSafe mapping sort initial initialSafe) input =
        (Semantic.child fields seed sort).operator family (meaning initial initialSafe input)

@[trust_claim] theorem growChildren_reads
    (grow : Surface.Derived.Declared.Generate.Growth children fields seed source)
    (growSafe : Safe.GrowthSafe grow)
    (family : FamilyHom (Semantic.Input seed) (Semantic.Output fields))
    (original : (environment source).Carrier) (reads : GrowthReads grow growSafe family original) :
    (first : Nat) →
      (rest : List Nat) →
      {context : Syntax.Core.Ctx} →
      (mapping : Syntax.Binding.Renaming source context) →
      (value : Syntax.Core.Val context (Syntax.Type.Ty.children (fun _ => seed) first rest)) →
      (valueSafe : Safe value Measure.Set.univ) →
      (input : (environment context).Carrier) →
      Matches mapping original input →
      meaning (Surface.Derived.Declared.Generate.growChildren grow first rest mapping value)
          (Safe.growChildren_safe grow growSafe first rest mapping value valueSafe) input =
        (Semantic.kids fields seed first rest).operator family (meaning value valueSafe input)
  | first, [], _, mapping, value, valueSafe, input, agrees =>
      reads mapping first value valueSafe input agrees
  | first, next :: rest, context, mapping, value, valueSafe, input, agrees => by
      let tailValue := Syntax.Core.Phrase.projectSecond (value.weaken (.data children fields first))
      have tailSafe : Safe tailValue Measure.Set.univ :=
        Safe.projectSecond (Safe.rename value (Syntax.Binding.Renaming.weaken _) valueSafe)
      have returnedSafe := Safe.pair (region := Measure.Set.univ)
        (Safe.var (.tail (.head : Syntax.Core.Var (.data children fields first :: context)
          (.data children fields first))))
        (Safe.var (.head : Syntax.Core.Var
          (Syntax.Type.Ty.children (.data children fields) next rest ::
            .data children fields first ::
            context)
          (Syntax.Type.Ty.children (.data children fields) next rest)))
      have tailCodeSafe := Safe.bind
        (Safe.growChildren_safe grow growSafe next rest
          (Syntax.Binding.Renaming.comp mapping (Syntax.Binding.Renaming.weaken _)) tailValue
          tailSafe)
        (Safe.lift (Safe.ret returnedSafe))
      refine (congrArg (fun reading : Hom _ _ => reading input)
          (meaning_congr
            (Safe.growChildren_safe grow growSafe first (next :: rest) mapping value valueSafe)
            (Safe.bind (growSafe mapping first _ (Safe.projectFirst valueSafe)) tailCodeSafe)
            (Surface.Derived.Declared.Generate.growChildren.eq_2
              grow first context mapping next rest value))).trans ?_
      refine (bind_embed_everywhere _ _
          (Safe.bind (growSafe mapping first _ (Safe.projectFirst valueSafe)) tailCodeSafe)
          (growSafe mapping first _ (Safe.projectFirst valueSafe)) tailCodeSafe input).trans
        ?_
      rw [Semantic.kids, PositiveMap.product_operator, product_apply]
      apply SFinite.bind_congr
      · exact (reads mapping first _ (Safe.projectFirst valueSafe) input agrees).trans
          (congrArg _ (first_reads value valueSafe input))
      · intro firstValue
        refine (bind_embed_everywhere _ _ tailCodeSafe
            (Safe.growChildren_safe grow growSafe next rest _ tailValue tailSafe)
            (Safe.lift (Safe.ret returnedSafe)) (firstValue, input)).trans
          ?_
        change SFinite.bind _ _ = SFinite.map (Space.pairLeft _ _ firstValue) _
        apply SFinite.bind_congr
        · refine (growChildren_reads grow growSafe family original reads next rest _ tailValue
              tailSafe (firstValue, input) (agrees.weaken _ firstValue)).trans
            ?_
          exact congrArg _
            ((second_reads _ (Safe.rename value (Syntax.Binding.Renaming.weaken _) valueSafe)
                _).trans
              (congrArg Prod.snd (weaken_reads value valueSafe _ input firstValue)))
        · intro restValue
          refine (lift_ret_apply _ (Safe.lift (Safe.ret returnedSafe)) returnedSafe
              (restValue, firstValue, input)).trans
            ?_
          rw [pair_reads _ _ (Safe.var _) (Safe.var _)]
          simp only [var_apply, lookup, Space.first, Space.second]
          rfl

@[trust_claim] theorem bind_map_reads {context : Syntax.Core.Ctx} {first result : Syntax.Type.Ty}
    (code : Syntax.Core.Code context .sfin first)
    (value : Syntax.Core.Val (first :: context) result) (codeSafe : Safe code Measure.Set.univ)
    (valueSafe : Safe value Measure.Set.univ) (function : Hom (space first) (space result))
    (input : (environment context).Carrier)
    (reads : ∀ binding, meaning value valueSafe (binding, input) = function binding) :
    meaning (.bind code (.lift (.ret value))) (Safe.bind codeSafe (Safe.lift (Safe.ret valueSafe)))
        input = SFinite.map function (meaning code codeSafe input) := by
  refine (bind_embed_everywhere _ _ (Safe.bind codeSafe (Safe.lift (Safe.ret valueSafe))) codeSafe
      (Safe.lift (Safe.ret valueSafe)) input).trans
    ?_
  apply SFinite.bind_congr rfl
  intro binding
  exact (lift_ret_apply value (Safe.lift (Safe.ret valueSafe)) valueSafe (binding, input)).trans
    (congrArg (SFinite.unit (space result)) (reads binding))

@[trust_claim] theorem growPart_reads
    (grow : Surface.Derived.Declared.Generate.Growth children fields seed source)
    (growSafe : Safe.GrowthSafe grow)
    (family : FamilyHom (Semantic.Input seed) (Semantic.Output fields))
    (original : (environment source).Carrier) (reads : GrowthReads grow growSafe family original)
    (field : Syntax.Type.Ty) :
    (children' : List Nat) →
      {context : Syntax.Core.Ctx} →
      (mapping : Syntax.Binding.Renaming source context) →
      (value : Syntax.Core.Val context (Syntax.Type.Ty.part (fun _ => seed) children' field)) →
      (valueSafe : Safe value Measure.Set.univ) →
      (input : (environment context).Carrier) →
      Matches mapping original input →
      meaning (Surface.Derived.Declared.Generate.growPart grow field children' mapping value)
          (Safe.growPart_safe grow growSafe field children' mapping value valueSafe) input =
        (Semantic.part fields seed field children').operator family (meaning value valueSafe input)
  | [], _, _, value, valueSafe, input, _ => lift_ret_apply value _ valueSafe input
  | first :: rest, context, mapping, value, valueSafe, input, agrees => by
      have pairSafe := Safe.pair (region := Measure.Set.univ)
        (Safe.projectFirst (Safe.rename value
          (Syntax.Binding.Renaming.weaken
            (Syntax.Type.Ty.children (.data children fields) first rest))
          valueSafe))
        (Safe.var .head)
      have mapped :=
        bind_map_reads
          (Surface.Derived.Declared.Generate.growChildren grow first rest mapping
            (.projectSecond value))
          _
          (Safe.growChildren_safe grow growSafe first rest mapping _ (Safe.projectSecond valueSafe))
          pairSafe
          (Space.pairLeft (space field)
            (space (Syntax.Type.Ty.children (.data children fields) first rest))
            (meaning value valueSafe input).1)
          input (fun binding => by
            rw [pair_reads _ _
                (Safe.projectFirst (Safe.rename value (Syntax.Binding.Renaming.weaken _) valueSafe))
                (Safe.var _),
              first_reads _ (Safe.rename value (Syntax.Binding.Renaming.weaken _) valueSafe)]
            change (_, _) = ((meaning value valueSafe input).1, binding)
            apply Prod.ext
            · exact congrArg
                (fun pair : (space (Syntax.Type.Ty.part (fun _ => seed) (first :: rest) field)).Carrier =>
                  pair.1)
                (weaken_reads value valueSafe _ input binding)
            · exact var_apply _ _ _)
      have partEqual : (Semantic.part fields seed field (first :: rest)).operator family
            (meaning value valueSafe input) =
          SFinite.map
            (Space.pairLeft (space field)
              (space (Syntax.Type.Ty.children (.data children fields) first rest))
              (meaning value valueSafe input).1)
            ((Semantic.kids fields seed first rest).operator family
              (meaning value valueSafe input).2) := by
        rw [Semantic.part, PositiveMap.product_operator]
        change SFinite.product _ _ (pure _ _, _) = _
        exact product_pure_left _ _
      refine mapped.trans (Eq.trans ?_ partEqual.symm)
      exact congrArg (SFinite.map _)
        ((growChildren_reads grow growSafe family original reads first rest mapping _
            (Safe.projectSecond valueSafe) input agrees).trans
          (congrArg _ (second_reads value valueSafe input)))

@[trust_claim] theorem growLayer_reads
    (grow : Surface.Derived.Declared.Generate.Growth children fields seed source)
    (growSafe : Safe.GrowthSafe grow)
    (family : FamilyHom (Semantic.Input seed) (Semantic.Output fields))
    (original : (environment source).Carrier) (reads : GrowthReads grow growSafe family original) :
    {ctors : List (List Nat)} →
      (list : Syntax.Type.FieldList ctors) →
      {context : Syntax.Core.Ctx} →
      (mapping : Syntax.Binding.Renaming source context) →
      (value : Syntax.Core.Val context (Syntax.Type.Ty.sumOf (list.parts (fun _ => seed)))) →
      (valueSafe : Safe value Measure.Set.univ) →
      (input : (environment context).Carrier) →
      Matches mapping original input →
      meaning (Surface.Derived.Declared.Generate.growLayer grow list mapping value)
          (Safe.growLayer_safe grow growSafe list mapping value valueSafe) input =
        (Semantic.layer fields seed list).operator family (meaning value valueSafe input)
  | _, .nil, _, _, _, _, input, _ => fail_apply Safe.failOn input
  | _, .cons field .nil, _, mapping, value, valueSafe, input, agrees =>
      growPart_reads grow growSafe family original reads field _ mapping value valueSafe input
        agrees
  | children' :: nextChildren :: _, .cons field (.cons next rest), context, mapping, value, valueSafe, input, agrees => by
      let left : Syntax.Core.Code (Syntax.Type.Ty.part (fun _ => seed) children' field :: context)
          .sfin (Syntax.Type.Ty.part (.data children fields) children' field) :=
        Surface.Derived.Declared.Generate.growPart grow field children'
          (Syntax.Binding.Renaming.comp mapping (Syntax.Binding.Renaming.weaken _)) (.var .head)
      let right : Syntax.Core.Code
          (Syntax.Type.Ty.sumOf
              ((Syntax.Type.FieldList.cons (children := nextChildren) next rest).parts
                (fun _ => seed)) :: context)
          .sfin
          (Syntax.Type.Ty.sumOf
            ((Syntax.Type.FieldList.cons (children := nextChildren) next rest).parts
              (.data children fields))) :=
        Surface.Derived.Declared.Generate.growLayer grow (.cons next rest)
          (Syntax.Binding.Renaming.comp mapping (Syntax.Binding.Renaming.weaken _)) (.var .head)
      have leftSafe : Safe left Measure.Set.univ :=
        Safe.growPart_safe grow growSafe field _ _ _ (Safe.var _)
      have rightSafe : Safe right Measure.Set.univ :=
        Safe.growLayer_safe grow growSafe (.cons next rest) _ _ (Safe.var _)
      have inlSafe := Safe.inl (region := Measure.Set.univ)
        (right := Syntax.Type.Ty.sumOf
          ((Syntax.Type.FieldList.cons (children := nextChildren) next rest).parts
            (.data children fields)))
        (Safe.var (.head : Syntax.Core.Var
          (Syntax.Type.Ty.part (.data children fields) children' field ::
            Syntax.Type.Ty.part (fun _ => seed) children' field ::
            context)
          _))
      have inrSafe := Safe.inr (region := Measure.Set.univ)
        (left := Syntax.Type.Ty.part (.data children fields) children' field)
        (Safe.var (.head : Syntax.Core.Var
          (Syntax.Type.Ty.sumOf
              ((Syntax.Type.FieldList.cons (children := nextChildren) next rest).parts
                (.data children fields)) ::
            Syntax.Type.Ty.sumOf
              ((Syntax.Type.FieldList.cons (children := nextChildren) next rest).parts
                (fun _ => seed)) ::
            context)
          _))
      have branchesSafe := sumCases_safe_everywhere valueSafe
        (Safe.bind leftSafe (Safe.lift (Safe.ret inlSafe)))
        (Safe.bind rightSafe (Safe.lift (Safe.ret inrSafe)))
      refine (sumCases_everywhere value _ _ branchesSafe valueSafe
          (Safe.bind leftSafe (Safe.lift (Safe.ret inlSafe)))
          (Safe.bind rightSafe (Safe.lift (Safe.ret inrSafe))) input).trans
        ?_
      rw [sumCases_apply]
      cases tagged : meaning value valueSafe input with
      | inl binding =>
          have mapped :=
            bind_map_reads left (.inl (.var .head)) leftSafe inlSafe (Space.inl _ _)
              (binding, input) (fun generated => by
                rw [inl_apply _ _ (Safe.var _), var_apply]
                rfl)
          have read := growPart_reads grow growSafe family original reads field children'
            (context := Syntax.Type.Ty.part (fun _ => seed) children' field :: context)
            (Syntax.Binding.Renaming.comp mapping (Syntax.Binding.Renaming.weaken _)) (.var .head)
            (Safe.var _) (binding, input) (agrees.weaken _ binding)
          rw [var_apply] at read
          exact mapped.trans (congrArg (SFinite.map (Space.inl _ _)) read)
      | inr binding =>
          have mapped :=
            bind_map_reads right (.inr (.var .head)) rightSafe inrSafe (Space.inr _ _)
              (binding, input) (fun generated => by
                rw [inr_apply _ _ (Safe.var _), var_apply]
                rfl)
          have read := growLayer_reads grow growSafe family original reads
            (.cons (children := nextChildren) next rest)
            (context := Syntax.Type.Ty.sumOf
                ((Syntax.Type.FieldList.cons (children := nextChildren) next rest).parts
                  (fun _ => seed)) :: context)
            (Syntax.Binding.Renaming.comp mapping (Syntax.Binding.Renaming.weaken _)) (.var .head)
            (Safe.var _) (binding, input) (agrees.weaken _ binding)
          rw [var_apply] at read
          exact mapped.trans (congrArg (SFinite.map (Space.inr _ _)) read)

end RePPL.Ch.Meaning.Declared.Generate.Meaning
