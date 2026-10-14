import Problib.QuasiBorel.SFinite.Product.Marginal
import RePPL.Ch.Memo
import RePPL.Ch.HigherOrder.Countable
import RePPL.Ch.HigherOrder.Operations
import RePPL.Ch.HigherOrder.Tensor
import Trust.Claim

set_option autoImplicit false

/-!
# Finite memo tables at arbitrary result types

A finite memoizer independently draws a table shaped like its key, then maps
that table to its lookup closure. The result may be a function or a law. Each
lookup uses the already drawn entry. Keys outside the structural finite
fragment still use the standard-Borel countable product.
-/

namespace RePPL.Ch.HigherOrder

open Problib Problib.QuasiBorel

/-- Recognize exactly the structural finite-key constructors. -/
@[trust_claim] def finiteKey? : {key : Ty} → Key key → Option (FiniteKey key)
  | _, .unit => some .unit
  | _, .bool => some .bool
  | _, .index shape => some (.index shape)
  | _, .product left right => do
      return .product (← finiteKey? left) (← finiteKey? right)
  | _, .sum left right => do
      return .sum (← finiteKey? left) (← finiteKey? right)
  | _, .nat | _, .tensor _ _ => none

@[trust_claim] theorem finiteKey?_key : {key : Ty} → (finite : FiniteKey key) →
    finiteKey? finite.key = some finite
  | _, .unit | _, .bool | _, .index _ => rfl
  | _, .product left right => by
      simp only [FiniteKey.key, finiteKey?, finiteKey?_key left, finiteKey?_key right]
      rfl
  | _, .sum left right => by
      simp only [FiniteKey.key, finiteKey?, finiteKey?_key left, finiteKey?_key right]
      rfl

@[trust_claim] theorem finiteKey?_sound {key : Ty} (evidence : Key key)
    (finite : FiniteKey key) (_found : finiteKey? evidence = some finite) :
    finite.key = evidence :=
  Option.some.inj ((Key.infer_eq finite.key).symm.trans (Key.infer_eq evidence))

/-- Joint lookup into a table, before currying its key. -/
@[trust_claim] noncomputable def finiteReadValue : {key τ : Ty} → (finite : FiniteKey key) →
    Hom (Space.product (space (finite.table τ)) (space key)) (space τ)
  | _, _, .unit => Space.first _ _
  | _, τ, .bool => {
      toFun := fun pair => match pair.2 with | true => pair.1.2 | false => pair.1.1
      map_random := by
        intro random accepted
        have selects := Space.selects_of_nonempty
          ⟨(Key.bool.countable.enumeration Semantics.base).encode,
            fun _ _ same => (Key.bool.countable.enumeration Semantics.base).encode_injective _ _ same⟩
          Key.bool.countable.firstOrder.singleton_measurable
          ⟨Real.Construction.Dedekind.zero⟩ (space τ)
          (index := fun seed => (random seed).2)
        exact selects accepted.2
          (fun key seed => match key with | true => (random seed).1.2 | false => (random seed).1.1)
          (fun key => by cases key; exact accepted.1.1; exact accepted.1.2) }
  | _, _, .index _ => Space.evaluate _ _
  | _, _, .product left right =>
      Hom.comp (finiteReadValue right)
        (Space.pair
          (Hom.comp (finiteReadValue left)
            (Space.pair (Space.first _ _)
              (Hom.comp (Space.first _ _) (Space.second _ _))))
          (Hom.comp (Space.second _ _) (Space.second _ _)))
  | _, _, .sum left right =>
      Hom.comp
        (Space.uncurry (Space.copair
          (Space.curry (Hom.comp (finiteReadValue left)
            (Space.pair (Hom.comp (Space.first _ _) (Space.second _ _)) (Space.first _ _))))
          (Space.curry (Hom.comp (finiteReadValue right)
            (Space.pair (Hom.comp (Space.second _ _) (Space.second _ _)) (Space.first _ _))))))
        (Space.swap _ _)

/-- A table becomes the function that reads its entries. -/
@[trust_claim] noncomputable def finiteLookup {key τ : Ty} (finite : FiniteKey key) :
    Hom (space (finite.table τ)) (space (.arrow key τ)) :=
  Space.curry (finiteReadValue finite)

/-- A body read at one fixed key, retaining its captured environment. -/
@[trust_claim] noncomputable def finiteFactor {Γ : Ctx} {key τ : Ty}
    (body : Hom (environment (key :: Γ)) (laws .prob (space τ)))
    (point : (space key).Carrier) : Hom (environment Γ) (laws .prob (space τ)) :=
  Hom.comp body (Space.pair (Hom.constant _ _ point) (Hom.identity _))

/-- Independently draw the table in the key's structural order. -/
@[trust_claim] noncomputable def finiteDrawValue : {Γ : Ctx} → {key τ : Ty} →
    (finite : FiniteKey key) →
    Hom (environment (key :: Γ)) (laws .prob (space τ)) →
    Hom (environment Γ) (laws .prob (space (finite.table τ)))
  | _, _, _, .unit, body => finiteFactor body ()
  | _, _, _, .bool, body => Probability.pair (finiteFactor body false) (finiteFactor body true)
  | _, _, τ, .index shape, body =>
      Hom.comp (Probability.map (ofEntries shape τ))
        (Laws.product .prob shape (finiteFactor body))
  | _, _, _, .product left right, body =>
      finiteDrawValue left (finiteDrawValue right (Hom.comp body {
        toFun := fun input => ((input.2.1, input.1), input.2.2)
        map_random := fun accepted => ⟨⟨accepted.2.1, accepted.1⟩, accepted.2.2⟩ }))
  | _, _, _, .sum left right, body =>
      Probability.pair
        (finiteDrawValue left (Hom.comp body
          (Space.productMap (Space.inl _ _) (Hom.identity _))))
        (finiteDrawValue right (Hom.comp body
          (Space.productMap (Space.inr _ _) (Hom.identity _))))

/-- Draw one finite table and return its lookup closure. -/
@[trust_claim] noncomputable def finiteMemValue {Γ : Ctx} {key τ : Ty} (finite : FiniteKey key)
    (body : Hom (environment (key :: Γ)) (laws .prob (space τ))) :
    Hom (environment Γ) (laws .prob (space (.arrow key τ))) :=
  Hom.comp (Probability.map (finiteLookup finite)) (finiteDrawValue finite body)

/-- Read the two Boolean keys together, retaining their joint law. -/
@[trust_claim] noncomputable def boolReads (τ : Ty) :
    Hom (space (.arrow .bool τ)) (space (.product τ τ)) :=
  Space.pair
    (Hom.comp (Space.evaluate _ _) (Space.pair (Hom.identity _) (Hom.constant _ _ false)))
    (Hom.comp (Space.evaluate _ _) (Space.pair (Hom.identity _) (Hom.constant _ _ true)))

@[trust_claim] theorem finiteMemValue_bool_joint {Γ : Ctx} {τ : Ty}
    (body : Hom (environment (.bool :: Γ)) (laws .prob (space τ)))
    (input : (environment Γ).Carrier) :
    Probability.map (boolReads τ) (finiteMemValue .bool body input) =
      Probability.product (space τ) (space τ) (body (false, input), body (true, input)) := by
  have inverse : Hom.comp (boolReads τ) (finiteLookup .bool) = Hom.identity _ :=
    Hom.ext fun _ => rfl
  have mapped : Probability.map (Hom.comp (boolReads τ) (finiteLookup .bool)) =
      Hom.identity (Probability.object (space (.product τ τ))) :=
    (congrArg (fun function : Hom (space (.product τ τ)) (space (.product τ τ)) =>
      Probability.map function) inverse).trans (Probability.map_id _)
  exact congrArg (fun function => function (finiteDrawValue .bool body input))
    ((Probability.map_comp _ _).symm.trans mapped)

/-- Reading the false key twice preserves one draw on the diagonal. -/
@[trust_claim] theorem finiteMemValue_bool_repeat {Γ : Ctx} {τ : Ty}
    (body : Hom (environment (.bool :: Γ)) (laws .prob (space τ)))
    (input : (environment Γ).Carrier) :
    Probability.map (Hom.comp (Space.pair (Hom.identity _) (Hom.identity _))
      (Hom.comp (Space.first _ _) (boolReads τ))) (finiteMemValue .bool body input) =
      Probability.map (Space.pair (Hom.identity _) (Hom.identity _)) (body (false, input)) := by
  simp only [Probability.map_comp, Hom.comp_apply]
  rw [finiteMemValue_bool_joint]
  congr 1
  apply SFinite.ofProbability_injective
  rw [SFinite.ofProbability_map, Probability.ofProbability_product]
  exact SFinite.product_first_probability _ _ (SFinite.ofProbability_probability _)

/-- The unique empty function exists without choosing an entry. -/
@[trust_claim] def emptyMemoFunction (τ : Ty) : (space (.arrow (.index [0]) τ)).Carrier where
  toFun := fun point => point.1.elim0
  map_random := by
    intro random _
    exact (random Real.Construction.Dedekind.zero).1.elim0

@[trust_claim] theorem finiteMemValue_empty {Γ : Ctx} {τ : Ty}
    (body : Hom (environment (.index [0] :: Γ)) (laws .prob (space τ)))
    (input : (environment Γ).Carrier) :
    finiteMemValue (.index [0]) body input = Probability.pure _ (emptyMemoFunction τ) := by
  let empty : (Space.pi fun _ : Fin 0 => Space.pi fun _ : Unit => space τ).Carrier :=
    fun point => point.elim0
  change Probability.map (finiteLookup (.index [0]))
    (Probability.map (ofEntries [0] τ)
      (Probability.map (Laws.reindex 0 [] (space τ))
        (Probability.pure _ empty))) = _
  rw [Probability.map_pure, Probability.map_pure]
  refine (Probability.map_pure (finiteLookup (.index [0]))
    (ofEntries [0] τ (Laws.reindex 0 [] (space τ) empty))).trans ?_
  apply congrArg (Probability.pure _)
  exact Hom.ext fun point => point.1.elim0

@[trust_claim] theorem finiteDrawValue_congr_at : {Γ Δ : Ctx} → {key τ : Ty} →
    (finite : FiniteKey key) →
    (left : Hom (environment (key :: Γ)) (laws .prob (space τ))) →
    (right : Hom (environment (key :: Δ)) (laws .prob (space τ))) →
    {leftInput : (environment Γ).Carrier} → {rightInput : (environment Δ).Carrier} →
    (∀ point : (space key).Carrier, left (point, leftInput) = right (point, rightInput)) →
    finiteDrawValue finite left leftInput = finiteDrawValue finite right rightInput
  | _, _, _, _, .unit, _, _, _, _, equal => equal ()
  | _, _, _, τ, .bool, _, _, _, _, equal =>
      congrArg (Probability.product (space τ) (space τ)).toFun
        (Prod.ext (equal false) (equal true))
  | _, _, _, _, .index shape, _, _, _, _, equal =>
      congrArg (Probability.map (ofEntries shape _)).toFun
        (Laws.product_congr_at .prob shape _ _ equal)
  | _, _, _, _, .product first second, _, _, _, _, equal =>
      finiteDrawValue_congr_at first _ _ fun point =>
        finiteDrawValue_congr_at second _ _ fun other => equal (point, other)
  | _, _, _, _, .sum first second, _, _, _, _, equal =>
      congrArg (Probability.product _ _).toFun (Prod.ext
        (finiteDrawValue_congr_at first _ _ fun point => equal (.inl point))
        (finiteDrawValue_congr_at second _ _ fun point => equal (.inr point)))

/-- Body laws agreeing at every key give the same memo law at those inputs. -/
@[trust_claim] theorem finiteMemValue_congr_at {Γ Δ : Ctx} {key τ : Ty} (finite : FiniteKey key)
    (left : Hom (environment (key :: Γ)) (laws .prob (space τ)))
    (right : Hom (environment (key :: Δ)) (laws .prob (space τ)))
    {leftInput : (environment Γ).Carrier} {rightInput : (environment Δ).Carrier}
    (equal : ∀ point : (space key).Carrier, left (point, leftInput) = right (point, rightInput)) :
    finiteMemValue finite left leftInput = finiteMemValue finite right rightInput :=
  congrArg (Probability.map (finiteLookup finite)).toFun
    (finiteDrawValue_congr_at finite left right equal)

/-- Finite keys admit every result; other keys retain the first-order carrier. -/
@[trust_claim] def MemoResult {key : Ty} (keyEvidence : Key key) (τ : Ty) : Prop :=
  match finiteKey? keyEvidence with
  | some _ => True
  | none => Semantics.FirstOrder τ

@[trust_claim] theorem MemoResult.firstOrder {key τ : Ty} (keyEvidence : Key key)
    (evidence : Semantics.FirstOrder τ) : MemoResult keyEvidence τ := by
  unfold MemoResult
  split <;> first | trivial | exact evidence

/-- Select the structural finite law, retaining the countable law at other keys. -/
@[trust_claim] noncomputable def selectedMemValue {Γ : Ctx} {key τ : Ty}
    (keyEvidence : Key key) (evidence : MemoResult keyEvidence τ)
    (body : Hom (environment (key :: Γ)) (laws .prob (space τ))) :
    Hom (environment Γ) (laws .prob (space (.arrow key τ))) :=
  match found : finiteKey? keyEvidence with
  | some finite => finiteMemValue finite body
  | none => memValue keyEvidence (by simpa only [MemoResult, found] using evidence) body

@[trust_claim] theorem selectedMemValue_finite {Γ : Ctx} {key τ : Ty} (finite : FiniteKey key)
    (evidence : MemoResult finite.key τ)
    (body : Hom (environment (key :: Γ)) (laws .prob (space τ))) :
    selectedMemValue finite.key evidence body = finiteMemValue finite body := by
  unfold selectedMemValue
  split
  · rename_i other found
    cases Option.some.inj (found.symm.trans (finiteKey?_key finite))
    rfl
  · rename_i found
    cases found.symm.trans (finiteKey?_key finite)

/-- The selected memo construction reads only the body laws at each key. -/
@[trust_claim] theorem selectedMemValue_congr_at {Γ Δ : Ctx} {key τ : Ty}
    (keyEvidence : Key key) (evidence : MemoResult keyEvidence τ)
    (left : Hom (environment (key :: Γ)) (laws .prob (space τ)))
    (right : Hom (environment (key :: Δ)) (laws .prob (space τ)))
    {leftInput : (environment Γ).Carrier} {rightInput : (environment Δ).Carrier}
    (equal : ∀ point : (space key).Carrier, left (point, leftInput) = right (point, rightInput)) :
    selectedMemValue keyEvidence evidence left leftInput =
      selectedMemValue keyEvidence evidence right rightInput := by
  unfold selectedMemValue
  split
  · exact finiteMemValue_congr_at _ _ _ equal
  · exact memValue_congr_at _ _ _ _ equal

end RePPL.Ch.HigherOrder
