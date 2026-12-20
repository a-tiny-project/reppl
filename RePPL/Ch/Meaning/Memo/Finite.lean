module

public import RePPL.Ch.Meaning.Space.Laws
public import RePPL.Ch.Meaning.Safe.Rules
public import RePPL.Ch.Meaning.Safe.Values
meta import Trust.Claim

/-!
# Finite tables of the global meaning

A finite key's table read and drawn by structural recursion on the key. The
read of a table safe everywhere at a key safe everywhere is safe everywhere,
and means the semantic lookup (`finiteRead_apply`); the draw of a body
safe everywhere is safe everywhere, and means the independently constructed
table law (`finiteDraws_apply`). A finite memo table means its desugaring
(`mem_finite_memo`). These mirror `interpret_finiteRead`,
`interpret_finiteDraws` and `interpret_mem_finite_memo`.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo.Finite

open Probability Probability.QuasiBorel

/-- Closes the safety of a substitution's image at a leaf: a variable, a
literal, an injection or a pair of variables. -/
local macro "image_safe" : tactic =>
  `(tactic| first
    | exact Safe.var _ | exact Safe.unit | exact Safe.bool _
    | exact Safe.inl (Safe.var _) | exact Safe.inr (Safe.var _)
    | exact Safe.pair (Safe.var _) (Safe.var _))

/-- Closes the agreement of a substitution's image with its variable's read at
such a leaf. -/
local macro "image_agrees" : tactic =>
  `(tactic| first
    | exact Safe.Values.var_apply _ _ _ | exact Safe.Rules.unit_apply _ _ | exact Safe.Rules.bool_apply _ _ _
    | (erw [Safe.Rules.inl_apply _ _ (Safe.var _), Safe.Values.var_apply]; rfl)
    | (erw [Safe.Rules.inr_apply _ _ (Safe.var _), Safe.Values.var_apply]; rfl)
    | (erw [Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _), Safe.Values.var_apply, Safe.Values.var_apply]; rfl))

/-- A finite read of a table and key safe everywhere is safe everywhere. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.finiteRead :
    {Γ : Syntax.Core.Ctx} →
      {key τ : Syntax.Type.Ty} →
      (finite : Surface.Derived.Memo.FiniteKey key) →
      (table : Syntax.Core.Val Γ (finite.table τ)) →
      (argument : Syntax.Core.Val Γ key) →
      Safe table Measure.Set.univ →
      Safe argument Measure.Set.univ →
      Safe (finite.read table argument) Measure.Set.univ
  | _, _, _, .unit, _, _, tableSafe, _ => tableSafe
  | _, _, _, .bool, _, _, tableSafe, keySafe =>
      Safe.iteOn keySafe (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.projectSecond tableSafe))
        (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.projectFirst tableSafe))
  | _, _, _, .index _, _, _, tableSafe, keySafe => Safe.tensorIndex tableSafe keySafe
  | _, _, _, .product left right, table, argument, tableSafe, keySafe =>
      Safe.finiteRead right _ _
        (Safe.finiteRead left table (Syntax.Core.Val.fst argument) tableSafe
          (Safe.projectFirst keySafe))
        (Safe.projectSecond keySafe)
  | _, _, _, .sum left right, table, _, tableSafe, keySafe =>
      Safe.valueSumCasesOn keySafe
        (Safe.safe_restrict _ (fun _ _ => trivial)
          (Safe.finiteRead left _ _
            (Safe.rename (Syntax.Core.Val.fst table) _ (Safe.projectFirst tableSafe)) (Safe.var _)))
        (Safe.safe_restrict _ (fun _ _ => trivial)
          (Safe.finiteRead right _ _
            (Safe.rename (Syntax.Core.Val.snd table) _ (Safe.projectSecond tableSafe))
            (Safe.var _)))

/-- The finite read everywhere is the lookup of the table's global meaning at
the key's. -/
@[trust_claim] theorem finiteRead_apply :
    {Γ : Syntax.Core.Ctx} →
      {key τ : Syntax.Type.Ty} →
      (finite : Surface.Derived.Memo.FiniteKey key) →
      (table : Syntax.Core.Val Γ (finite.table τ)) →
      (argument : Syntax.Core.Val Γ key) →
      (safe : Safe (finite.read table argument) Measure.Set.univ) →
      (tableSafe : Safe table Measure.Set.univ) →
      (keySafe : Safe argument Measure.Set.univ) →
      (input : (Space.Types.environment Γ).Carrier) →
      Safe.Meaning.meaning (finite.read table argument) safe input =
        Space.Memo.finiteLookup (τ := τ) finite (Safe.Meaning.meaning table tableSafe input)
          (Safe.Meaning.meaning argument keySafe input)
  | _, _, _, .unit, _, _, _, _, _, _ => rfl
  | _, _, _, .bool, table, argument, safe, tableSafe, keySafe, input => by
      refine (Safe.Values.ite_apply argument (Syntax.Core.Val.snd table) (Syntax.Core.Val.fst table)
          safe keySafe (Safe.projectSecond tableSafe) (Safe.projectFirst tableSafe) input).trans
        ?_
      rw [Safe.Rules.projectSecond_apply _ _ tableSafe, Safe.Rules.projectFirst_apply _ _ tableSafe]
      cases Safe.Meaning.meaning argument keySafe input <;> rfl
  | _, _, _, .index _, table, argument, safe, tableSafe, keySafe, input =>
      Safe.Rules.tensorIndex_apply table argument safe tableSafe keySafe input
  | _, _, _, .product left right, table, argument, safe, tableSafe, keySafe, input => by
      have inner := Safe.finiteRead left table (Syntax.Core.Val.fst argument) tableSafe
        (Safe.projectFirst keySafe)
      dsimp only [Surface.Derived.Memo.FiniteKey.read]
      erw [finiteRead_apply right _ (Syntax.Core.Val.snd argument) safe inner (Safe.projectSecond keySafe) input,
        finiteRead_apply left table (Syntax.Core.Val.fst argument) inner tableSafe (Safe.projectFirst keySafe)
          input, Safe.Rules.projectFirst_apply _ _ keySafe, Safe.Rules.projectSecond_apply _ _ keySafe]
      rfl
  | Γ, _, τ, @Surface.Derived.Memo.FiniteKey.sum α β left right, table, argument, safe, tableSafe, keySafe, input => by
      have leftTable := Safe.rename (Syntax.Core.Val.fst table) (Syntax.Binding.Renaming.weaken α)
        (Safe.projectFirst tableSafe)
      have rightTable := Safe.rename (Syntax.Core.Val.snd table) (Syntax.Binding.Renaming.weaken β)
        (Safe.projectSecond tableSafe)
      have leftSafe := Safe.finiteRead left ((Syntax.Core.Val.fst table).weaken α) (.var .head)
        leftTable (Safe.var _)
      have rightSafe := Safe.finiteRead right ((Syntax.Core.Val.snd table).weaken β) (.var .head)
        rightTable (Safe.var _)
      refine (Safe.Values.valueSumCases_apply argument _ _ safe keySafe leftSafe rightSafe
          input).trans
        ?_
      rw [Space.Operations.sumCases_apply]
      cases found : Safe.Meaning.meaning argument keySafe input with
      | inl point =>
          dsimp only
          erw [finiteRead_apply (Γ := α :: Γ) left ((Syntax.Core.Val.fst table).weaken α) (.var .head)
            leftSafe leftTable (Safe.var _) (point, input), Safe.Values.var_apply]
          exact congrArg (fun entry => Space.Memo.finiteLookup (τ := τ) left entry point)
            ((Safe.Meaning.rename_at (Syntax.Core.Val.fst table) (Safe.projectFirst tableSafe)
                (Syntax.Binding.Renaming.weaken α) leftTable (point, input) input
                (fun _ => rfl)).trans
              (Safe.Rules.projectFirst_apply _ _ tableSafe input))
      | inr point =>
          dsimp only
          erw [finiteRead_apply (Γ := β :: Γ) right ((Syntax.Core.Val.snd table).weaken β) (.var .head)
            rightSafe rightTable (Safe.var _) (point, input), Safe.Values.var_apply]
          exact congrArg (fun entry => Space.Memo.finiteLookup (τ := τ) right entry point)
            ((Safe.Meaning.rename_at (Syntax.Core.Val.snd table) (Safe.projectSecond tableSafe)
                (Syntax.Binding.Renaming.weaken β) rightTable (point, input) input
                (fun _ => rfl)).trans
              (Safe.Rules.projectSecond_apply _ _ tableSafe input))

/-- Two draws safe everywhere, paired, are safe everywhere. -/
@[trust_claim] theorem pairDraws_safe {Γ : Syntax.Core.Ctx} {α β : Syntax.Type.Ty}
    {first : Syntax.Core.Code Γ .prob α} {second : Syntax.Core.Code Γ .prob β}
    (firstSafe : Safe first Measure.Set.univ) (secondSafe : Safe second Measure.Set.univ) :
    Safe
      (Syntax.Core.Phrase.bind first
        (Syntax.Core.Phrase.bind (second.weaken α)
          (.ret (.pair (.var (.tail .head)) (.var .head)))))
      Measure.Set.univ :=
  Safe.Meaning.bind_safe _ _ firstSafe
    (Safe.safe_restrict _ (fun _ _ => trivial)
      (Safe.Meaning.bind_safe _ _ (Safe.rename second (Syntax.Binding.Renaming.weaken α) secondSafe)
        (Safe.safe_restrict _ (fun _ _ => trivial)
          (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))))))

/-- A finite draw of a body safe everywhere is safe everywhere. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.finiteDraws :
    {Γ : Syntax.Core.Ctx} →
      {key τ : Syntax.Type.Ty} →
      (finite : Surface.Derived.Memo.FiniteKey key) →
      {body : Syntax.Core.Code (key :: Γ) .prob τ} →
      Safe body Measure.Set.univ →
      Safe (finite.draws body) Measure.Set.univ
  | _, _, _, .unit, body, bodySafe =>
      Safe.subst body _ (fun boundVar => by cases boundVar <;> image_safe) bodySafe
  | _, _, _, .bool, body, bodySafe =>
      pairDraws_safe (Safe.subst body _
          (fun boundVar => by cases boundVar <;> image_safe) bodySafe)
        (Safe.subst body _ (fun boundVar => by cases boundVar <;> image_safe) bodySafe)
  | _, _, _, .index _, body, bodySafe =>
      Safe.vmap (Safe.tabulateOn (Safe.var _))
        (Safe.safe_restrict body (fun _ _ => trivial) bodySafe)
  | _, _, _, .product left right, body, bodySafe =>
      Safe.finiteDraws left
        (Safe.finiteDraws right
          (Safe.subst body Surface.Derived.Memo.FiniteKey.uncurry
            (fun boundVar => by cases boundVar <;> image_safe) bodySafe))
  | _, _, _, .sum left right, body, bodySafe =>
      pairDraws_safe
        (Safe.finiteDraws left
          (Safe.subst body _
            (fun boundVar => by cases boundVar <;> image_safe) bodySafe))
        (Safe.finiteDraws right
          (Safe.subst body _ (fun boundVar => by cases boundVar <;> image_safe) bodySafe))

/-- Two independent draws, paired, everywhere. -/
@[trust_claim] theorem pairDraws_apply {Γ : Syntax.Core.Ctx} {α β : Syntax.Type.Ty}
    (first : Syntax.Core.Code Γ .prob α) (second : Syntax.Core.Code Γ .prob β)
    (safe : Safe
      (Syntax.Core.Phrase.bind first
        (Syntax.Core.Phrase.bind (second.weaken α)
          (.ret (.pair (.var (.tail .head)) (.var .head)))))
      Measure.Set.univ)
    (firstSafe : Safe first Measure.Set.univ) (secondSafe : Safe second Measure.Set.univ) :
    Safe.Meaning.meaning
        (Syntax.Core.Phrase.bind first
          (Syntax.Core.Phrase.bind (second.weaken α)
            (.ret (.pair (.var (.tail .head)) (.var .head)))))
        safe =
      Probability.pair (Safe.Meaning.meaning first firstSafe)
        (Safe.Meaning.meaning second secondSafe) := by
  have weakSafe := Safe.rename second (Syntax.Binding.Renaming.weaken α) secondSafe
  have returnSafe : Safe
      (Syntax.Core.Code.ret (context := β :: α :: Γ) (.pair (.var (.tail .head)) (.var .head)))
      Measure.Set.univ := Safe.ret (Safe.pair (Safe.var _) (Safe.var _))
  have innerSafe := Safe.Meaning.bind_safe (second.weaken α)
    (.ret (.pair (.var (.tail .head)) (.var .head))) weakSafe
    (Safe.safe_restrict _ (fun _ _ => trivial) returnSafe)
  apply Space.Laws.ext_embed .prob
  intro input
  erw [Safe.Meaning.bind_embed_everywhere (left := .prob) (right := .prob) first _ safe firstSafe innerSafe
    input]
  change _ = SFinite.ofProbability (Probability.product (Space.Types.space α)
    (Space.Types.space β) (Safe.Meaning.meaning first firstSafe input, Safe.Meaning.meaning second secondSafe input))
  rw [Probability.ofProbability_product, SFinite.product_apply]
  apply congrArg (SFinite.bind _)
  apply Hom.ext
  intro value
  refine (Safe.Meaning.bind_embed_everywhere (context := α :: Γ) (left := .prob) (right := .prob)
      (second.weaken α) (.ret (.pair (.var (.tail .head)) (.var .head))) innerSafe weakSafe
      returnSafe (value, input)).trans
    ?_
  have same := Safe.Meaning.rename_at second secondSafe (Syntax.Binding.Renaming.weaken α) weakSafe
    (value, input) input (fun _ => rfl)
  have kernel : Hom.comp (Space.Monad.Laws.embed .prob (Space.Types.space (.product α β)))
        (Hom.comp
          (Safe.Meaning.meaning
            (Syntax.Core.Code.ret (context := β :: α :: Γ)
              (.pair (.var (.tail .head)) (.var .head)))
            returnSafe)
          (Space.pair (Hom.identity (Space.Types.space β))
            (Hom.constant (Space.Types.space β) (Space.Types.environment (α :: Γ))
              (value, input)))) =
      Hom.comp (SFinite.unit (Space.Types.space (.product α β)))
        (Space.pairLeft (Space.Types.space α) (Space.Types.space β) value) :=
    Hom.ext fun second => by
      show Space.Monad.Laws.embed .prob _
          (Safe.Meaning.meaning _ returnSafe (second, (value, input))) = _
      rw [Safe.Rules.ret_everywhere_of _ returnSafe (Safe.pair (Safe.var _) (Safe.var _)),
        Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _), Safe.Values.var_apply,
        Safe.Values.var_apply]
      exact Space.Laws.embed_unit .prob _
  rw [kernel]
  change SFinite.map (Space.pairLeft (Space.Types.space α) (Space.Types.space β) value)
      (SFinite.ofProbability (Safe.Meaning.meaning (second.weaken α) weakSafe (value, input))) =
    SFinite.map (Space.pairLeft (Space.Types.space α) (Space.Types.space β) value)
      (SFinite.ofProbability (Safe.Meaning.meaning second secondSafe input))
  exact congrArg
    (fun law =>
      SFinite.map (Space.pairLeft (Space.Types.space α) (Space.Types.space β) value)
        (SFinite.ofProbability law))
    same

/-- Drawing the table everywhere gives the independently constructed table
law of the body's global meaning. -/
@[trust_claim] theorem finiteDraws_apply :
    {Γ : Syntax.Core.Ctx} →
      {key τ : Syntax.Type.Ty} →
      (finite : Surface.Derived.Memo.FiniteKey key) →
      (body : Syntax.Core.Code (key :: Γ) .prob τ) →
      (bodySafe : Safe body Measure.Set.univ) →
      Safe.Meaning.meaning (finite.draws body) (Safe.finiteDraws finite bodySafe) =
        Space.Memo.finiteDrawValue finite (Safe.Meaning.meaning body bodySafe)
  | Γ, _, _, .unit, body, bodySafe =>
      Hom.ext fun input =>
        Safe.Meaning.subst_at body bodySafe _
          (fun boundVar => by cases boundVar <;> image_safe) _ input ((), input)
          (fun boundVar => by cases boundVar <;> image_agrees)
  | Γ, _, _, .bool, body, bodySafe => by
      have falseSafe := Safe.subst body
        (Syntax.Binding.Substitution.single (context := Γ) (.bool false))
        (fun boundVar => by cases boundVar <;> image_safe) bodySafe
      have trueSafe := Safe.subst body
        (Syntax.Binding.Substitution.single (context := Γ) (.bool true))
        (fun boundVar => by cases boundVar <;> image_safe) bodySafe
      dsimp only [Surface.Derived.Memo.FiniteKey.draws]
      erw [pairDraws_apply _ _ _ falseSafe trueSafe]
      apply Hom.ext
      intro input
      change Probability.product _ _ (_, _) = Probability.product _ _ (_, _)
      congr 1
      apply Prod.ext
      · exact Safe.Meaning.subst_at body bodySafe (Syntax.Binding.Substitution.single (.bool false))
          (fun boundVar => by cases boundVar <;> image_safe) falseSafe input (false, input)
          (fun boundVar => by cases boundVar <;> image_agrees)
      · exact Safe.Meaning.subst_at body bodySafe (Syntax.Binding.Substitution.single (.bool true))
          (fun boundVar => by cases boundVar <;> image_safe) trueSafe input (true, input)
          (fun boundVar => by cases boundVar <;> image_agrees)
  | _, _, _, .index shape, body, bodySafe =>
      Hom.ext fun input =>
        (Safe.Values.vmap_apply (.tabulate (.var .head)) body _ (Safe.tabulate (Safe.var _))
            bodySafe input).trans
          (congrArg (Space.Tensor.Laws.map .prob (Space.Tensor.ofEntries shape _)).toFun
            (Space.Tensor.Laws.product_congr_at .prob shape _ _ fun index =>
              congrArg (Safe.Meaning.meaning body bodySafe).toFun
                (Prod.ext
                  ((Safe.Values.tabulate_apply _ _ (Safe.var _) input index).trans
                    (Safe.Values.var_apply _ _ _))
                  rfl)))
  | Γ, _, _, @Surface.Derived.Memo.FiniteKey.product α β left right, body, bodySafe => by
      have nestedSafe := Safe.subst body Surface.Derived.Memo.FiniteKey.uncurry
        (fun boundVar => by cases boundVar <;> image_safe) bodySafe
      dsimp only [Surface.Derived.Memo.FiniteKey.draws]
      erw [finiteDraws_apply left _ (Safe.finiteDraws right nestedSafe),
        finiteDraws_apply right _ nestedSafe]
      apply Hom.ext
      intro input
      apply Space.Memo.finiteDrawValue_congr_at left
      intro first
      apply Space.Memo.finiteDrawValue_congr_at right
      intro second
      exact Safe.Meaning.subst_at (target := β :: α :: Γ) body bodySafe
        Surface.Derived.Memo.FiniteKey.uncurry
        (fun boundVar => by cases boundVar <;> image_safe) nestedSafe (second, (first, input))
        ((first, second), input) (fun boundVar => by cases boundVar <;> image_agrees)
  | Γ, _, _, @Surface.Derived.Memo.FiniteKey.sum α β left right, body, bodySafe => by
      have firstSafe := Safe.subst body (Surface.Derived.Memo.FiniteKey.inject (.inl (.var .head)))
        (fun boundVar => by cases boundVar <;> image_safe) bodySafe
      have secondSafe := Safe.subst body (Surface.Derived.Memo.FiniteKey.inject (.inr (.var .head)))
        (fun boundVar => by cases boundVar <;> image_safe) bodySafe
      dsimp only [Surface.Derived.Memo.FiniteKey.draws]
      erw [pairDraws_apply _ _ _ (Safe.finiteDraws left firstSafe)
        (Safe.finiteDraws right secondSafe),
        finiteDraws_apply left _ firstSafe, finiteDraws_apply right _ secondSafe]
      apply Hom.ext
      intro input
      change Probability.product _ _ (_, _) = Probability.product _ _ (_, _)
      congr 1
      apply Prod.ext
      · apply Space.Memo.finiteDrawValue_congr_at left
        intro point
        exact Safe.Meaning.subst_at (target := α :: Γ) body bodySafe _
          (fun boundVar => by cases boundVar <;> image_safe) firstSafe (point, input)
          (.inl point, input) (fun boundVar => by cases boundVar <;> image_agrees)
      · apply Space.Memo.finiteDrawValue_congr_at right
        intro point
        exact Safe.Meaning.subst_at (target := β :: Γ) body bodySafe _
          (fun boundVar => by cases boundVar <;> image_safe) secondSafe (point, input)
          (.inr point, input) (fun boundVar => by cases boundVar <;> image_agrees)

/-- A finite memo's desugaring is safe everywhere when its body is. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.finiteMemo {Γ : Syntax.Core.Ctx}
    {key τ : Syntax.Type.Ty} (finite : Surface.Derived.Memo.FiniteKey key)
    {body : Syntax.Core.Code (key :: Γ) .prob τ} (bodySafe : Safe body Measure.Set.univ) :
    Safe (finite.memo body) Measure.Set.univ :=
  Safe.Meaning.bind_safe _ _ (Safe.finiteDraws finite bodySafe)
    (Safe.safe_restrict _ (fun _ _ => trivial)
      (Safe.ret (Safe.lam (Safe.finiteRead (τ := τ) finite _ _ (Safe.var _) (Safe.var _)))))

/-- A finite memo table everywhere draws the same law as its desugaring: the
table drawn, then returned as its lookup. -/
@[trust_claim] theorem mem_finite_memo {Γ : Syntax.Core.Ctx} {key τ : Syntax.Type.Ty}
    (finite : Surface.Derived.Memo.FiniteKey key) (body : Syntax.Core.Code (key :: Γ) .prob τ)
    (bodySafe : Safe body Measure.Set.univ) :
    Safe.Meaning.meaning (Syntax.Core.Code.mem finite.key body) (Safe.mem_finite finite bodySafe) =
      Safe.Meaning.meaning (finite.memo body) (Safe.finiteMemo finite bodySafe) := by
  have readSafe : Safe
      (finite.read (result := τ)
        (.var (.tail .head) : Syntax.Core.Val (key :: finite.table τ :: Γ) (finite.table τ))
        (.var .head))
      Measure.Set.univ := Safe.finiteRead finite _ _ (Safe.var _) (Safe.var _)
  have returnSafe : Safe
      (Syntax.Core.Code.ret (context := finite.table τ :: Γ)
        (.lam (finite.read (.var (.tail .head)) (.var .head))))
      Measure.Set.univ := Safe.ret (Safe.lam readSafe)
  apply Hom.ext
  intro input
  refine Eq.trans ?_
    (Safe.Meaning.bind_apply_everywhere (finite.draws body) _ (Safe.finiteMemo finite bodySafe)
      (Safe.finiteDraws finite bodySafe) returnSafe input).symm
  rw [Safe.Values.mem_finite finite body bodySafe, finiteDraws_apply finite body bodySafe,
    Space.Monad.Laws.sequence_apply]
  change Probability.bind (Space.Memo.finiteDrawValue finite (Safe.Meaning.meaning body bodySafe) input)
      (Hom.comp (Probability.unit _) (Space.Memo.finiteLookup finite)) =
    Probability.bind (Space.Memo.finiteDrawValue finite (Safe.Meaning.meaning body bodySafe) input) _
  refine congrArg
    (Probability.bind
      (Space.Memo.finiteDrawValue finite (Safe.Meaning.meaning body bodySafe) input))
    (Hom.ext fun table =>
      (congrArg (Probability.pure _) (Hom.ext fun point => ?_)).trans
        (Safe.Rules.ret_everywhere_of _ returnSafe (Safe.lam readSafe) (table, input)).symm)
  rw [Safe.Values.lam_apply (finite.read (.var (.tail .head)) (.var .head)) (Safe.lam readSafe)
      readSafe (table, input) point,
    finiteRead_apply (Γ := key :: finite.table τ :: Γ) finite (.var (.tail .head)) (.var .head)
      readSafe (Safe.var _) (Safe.var _) (point, (table, input)),
    Safe.Values.var_apply, Safe.Values.var_apply]
  rfl

end RePPL.Ch.Meaning.Memo.Finite
