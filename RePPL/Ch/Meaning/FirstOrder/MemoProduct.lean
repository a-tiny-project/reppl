module

public import RePPL.Ch.Meaning.FirstOrder.Values
public import RePPL.Ch.Meaning.Space.Countable
public import RePPL.Ch.Meaning.Space.Memo
public import RePPL.Ch.Meaning.FirstOrder.ProductRead
public import RePPL.Ch.Meaning.Space.Tensor
public import Probability.QuasiBorel.Measurable.StandardBorel
public import Probability.QuasiBorel.Probability.StandardBorel
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# Product laws of folds and memo tables

A shape fold and a memoizer's table each have the complete joint product law
on their first-order carriers. A finite key's table is read by a finite draw,
whose law is the product of the body's laws at the keys; product laws are
unique, so the finite and countable memo laws agree, and the selected memo
meaning is the countable one at every first-order result.
-/

namespace RePPL.Ch.Meaning.FirstOrder.MemoProduct

open Probability

/-- The finite fold has the full cylinder law, including the empty cylinder. -/
theorem finProduct_isProduct {α β : Type} {source : Measure.Space α} {target : Measure.Space β}
    (input : α) :
    (count : Nat) →
      (family : Fin count → Carrier.Kernel.GradedKernel source target .prob) →
      Measure.Pi.IsProduct ((Carrier.Kernel.GradedKernel.finProduct count family).kernel input)
        (fun index => (family index).kernel input)
  | 0, _ => by
      intro keys _ sets _
      have empty : keys = [] := by
        cases keys with
        | nil => rfl
        | cons key _ => exact key.elim0
      rw [empty, Measure.Pi.cylinder_nil]
      exact (Measure.Measure.IsProbability.dirac _ _).univ_eq_one
  | count + 1, family => by
      change Measure.Pi.IsProduct
        ((((family 0).pair (Carrier.Kernel.GradedKernel.finProduct count
          (fun index => family index.succ))).kernel input).map _ _) _
      rw [Carrier.Kernel.GradedKernel.pair_apply]
      exact ((finProduct_isProduct input count (fun index => family index.succ)).cons
          ((family 0).kernel input) ((family 0).probability rfl input)
          ((Carrier.Kernel.GradedKernel.finProduct count _).sfinite.measure input)
          (Carrier.Kernel.GradedKernel.cons_measurable target count)).congr_laws
        fun index => by cases index using Fin.cases <;> rfl

private theorem singleton_isProduct {β : Type} {target : Measure.Space β}
    (measure : Measure.Measure target) (probability : measure.IsProbability) :
    Measure.Pi.IsProduct
      (measure.map (fun value (_ : Unit) => value)
        (Measure.Space.pi_measurable fun _ => Measure.MeasurableMap.identity target))
      (fun _ => measure) := by
  intro keys distinct sets measurable
  cases keys with
  | nil =>
      rw [Measure.Pi.cylinder_nil]
      exact (probability.map _ _).univ_eq_one
  | cons key rest =>
      have empty : rest = [] := by
        cases rest with
        | nil => rfl
        | cons next _ =>
            exact False.elim
              ((List.nodup_cons.mp distinct).1 (by cases key; cases next; exact List.Mem.head _))
      subst empty
      rw [Measure.Measure.map_apply _ _ _ (Measure.Pi.cylinder_measurable measurable),
        Measure.Pi.massProduct_cons, Measure.Pi.massProduct_nil, Real.ENNReal.mul_one]
      apply congrArg measure
      exact Measure.Set.ext fun value =>
        ⟨fun inside => inside key (List.Mem.head _),
          fun inside index _ => by cases key; cases index; exact inside⟩

/-- The shape fold has the complete joint product law. -/
theorem product_isProduct {α β : Type} {source : Measure.Space α} {target : Measure.Space β}
    (input : α) (shape : Syntax.Type.Shape)
    (family : Syntax.Type.Shape.Index shape → Carrier.Kernel.GradedKernel source target .prob) :
    Measure.Pi.IsProduct ((Carrier.Kernel.GradedKernel.product shape family).kernel input)
      (fun index => (family index).kernel input) := by
  rw [Carrier.Kernel.GradedKernel.product_flat]
  exact ((finProduct_isProduct input (Syntax.Type.Shape.size shape)
      fun place => family (Syntax.Type.Shape.unposition shape place)).reindex
    (Syntax.Type.Shape.position shape) fun first second same => by
      rw [← Syntax.Type.Shape.unposition_position shape first, same,
        Syntax.Type.Shape.unposition_position]).congr_laws
    fun index => by rw [Syntax.Type.Shape.unposition_position]

private noncomputable def finiteEntries {key τ : Syntax.Type.Ty} {β : Type}
    (finite : Surface.Derived.Memo.FiniteKey key) (read : (Space.Types.space τ).Carrier → β) :
    (Space.Types.space (finite.table τ)).Carrier → key.denote Carrier.Base.base → β :=
  fun table point =>
    read (Space.Memo.finiteLookup (τ := τ) finite table
      (Space.Comparison.ofAtomic finite.key.firstOrder point))

private theorem finiteEntries_measurable {key τ : Syntax.Type.Ty} {β : Type}
    {target : Measure.Space β} (finite : Surface.Derived.Memo.FiniteKey key)
    (read : (Space.Types.space τ).Carrier → β)
    (measurable : Measure.MeasurableMap (Space.Types.space τ).toMeasurable target read) :
    Measure.MeasurableMap (Space.Types.space (finite.table τ)).toMeasurable
      (Measure.Space.pi fun _ : key.denote Carrier.Base.base => target)
      (finiteEntries finite read) :=
  Measure.Space.pi_measurable fun point =>
    Measure.MeasurableMap.comp measurable
      (QuasiBorel.Hom.comp (Space.Memo.finiteReadValue (τ := τ) finite)
        (QuasiBorel.Space.pair (QuasiBorel.Hom.identity _)
          (QuasiBorel.Hom.constant _ _
            (Space.Comparison.ofAtomic finite.key.firstOrder point)))).toMeasurable

private theorem bool_isProduct {β : Type} {target : Measure.Space β}
    (first second : Measure.Measure target) (firstProbability : first.IsProbability)
    (secondProbability : second.IsProbability) :
    Measure.Pi.IsProduct ((Measure.Measure.prod first second
          (Measure.Measure.SigmaFinite.ofFinite secondProbability.to_finite).toSFinite).map
        (fun pair key =>
          match key with
          | false => pair.1
          | true => pair.2)
        (Measure.Space.pi_measurable
          fun key => by
            cases key; exact Measure.Space.first_measurable _
              _; exact Measure.Space.second_measurable _ _)) (fun key =>
                match key with
                | false => first
                | true => second) := by
  let encode : Bool → Unit ⊕ Unit := fun key =>
    match key with
    | false => .inl ()
    | true => .inr ()
  have injective : Function.Injective encode := by
    intro first second same
    cases first <;> cases second <;> first | rfl | contradiction
  have joint := ((singleton_isProduct first firstProbability).sum
      (singleton_isProduct second secondProbability) (Measure.Space.pi_measurable fun (key : Unit ⊕
        Unit) => by
        cases key with
        | inl key =>
            exact Measure.MeasurableMap.comp
              (Measure.Space.coordinate_measurable (fun _ : Unit => target) key)
              (Measure.Space.first_measurable (Measure.Space.pi fun _ : Unit => target)
                (Measure.Space.pi fun _ : Unit => target))
        | inr key =>
            exact Measure.MeasurableMap.comp
              (Measure.Space.coordinate_measurable (fun _ : Unit => target) key)
              (Measure.Space.second_measurable (Measure.Space.pi fun _ : Unit => target)
                (Measure.Space.pi fun _ : Unit => target)))).reindex encode injective
  have liftedMeasurable : Measure.MeasurableMap target (Measure.Space.pi fun _ : Unit => target)
      (fun value (_ : Unit) => value) := Measure.Space.pi_measurable fun _ =>
    Measure.MeasurableMap.identity target
  let secondFinite := (Measure.Measure.SigmaFinite.ofFinite secondProbability.to_finite).toSFinite
  have mapped := Measure.Measure.prod_map first second secondFinite (fun value (_ : Unit) => value)
    (fun value (_ : Unit) => value) liftedMeasurable liftedMeasurable
  rw [Measure.Measure.prod_certificate_irrelevant _ _ _
      (secondFinite.map (fun value (_ : Unit) => value) liftedMeasurable),
    ← mapped, Measure.Measure.map_comp, Measure.Measure.map_comp] at joint
  change Measure.Pi.IsProduct ((_ : Measure.Measure (Measure.Space.product target target)).map
    (fun pair key => Sum.elim (fun _ => pair.1) (fun _ => pair.2) (encode key)) _) _ at joint
  have equal : (fun (pair : β × β) key =>
        Sum.elim (fun _ : Unit => pair.1) (fun _ : Unit => pair.2) (encode key)) =
      fun pair key =>
        match key with
        | false => pair.1
        | true => pair.2 := by
    funext pair key
    cases key <;> rfl
  rw [Measure.Measure.map_congr_function _ _ (Measure.Space.pi_measurable fun key => by
        cases key; exact Measure.Space.first_measurable target target
        exact Measure.Space.second_measurable target target) equal] at joint
  exact joint.congr_laws fun key => by cases key <;> rfl

/-- Every measurable reading of a finite table has the full joint product law. -/
private theorem finiteDraw_isProduct :
    {β : Type} →
      {target : Measure.Space β} →
      {Γ : Syntax.Core.Ctx} →
      {key τ : Syntax.Type.Ty} →
      (finite : Surface.Derived.Memo.FiniteKey key) →
      (body : QuasiBorel.Hom (Space.Types.environment (key :: Γ))
        (Space.Monad.laws .prob (Space.Types.space τ))) →
      (input : (Space.Types.environment Γ).Carrier) →
      (read : (Space.Types.space τ).Carrier → β) →
      (measurable : Measure.MeasurableMap (Space.Types.space τ).toMeasurable target read) →
      Measure.Pi.IsProduct
        ((QuasiBorel.SFinite.ofProbability (Space.Memo.finiteDrawValue finite body input)).val.map
          (finiteEntries finite read) (finiteEntries_measurable finite read measurable))
        (fun point =>
          (QuasiBorel.SFinite.ofProbability
              (body (Space.Comparison.ofAtomic finite.key.firstOrder point, input))).val.map
            read measurable)
  | _, _, _, _, _, .unit, body, input, read, measurable => by
      have joint := singleton_isProduct
        ((QuasiBorel.SFinite.ofProbability (body ((), input))).val.map read measurable)
        ((QuasiBorel.SFinite.ofProbability_probability _).map read measurable)
      rw [Measure.Measure.map_comp] at joint
      exact joint
  | _, _, _, _, τ, .bool, body, input, read, measurable => by
      have joint := bool_isProduct
        ((QuasiBorel.SFinite.ofProbability (body (false, input))).val.map read measurable)
        ((QuasiBorel.SFinite.ofProbability (body (true, input))).val.map read measurable)
        ((QuasiBorel.SFinite.ofProbability_probability _).map read measurable)
        ((QuasiBorel.SFinite.ofProbability_probability _).map read measurable)
      rw [← ProductRead.product_read measurable measurable _ _
          (Measure.Measure.SigmaFinite.ofFinite
            ((QuasiBorel.SFinite.ofProbability_probability (body (true, input))).map read
              measurable).to_finite).toSFinite
          rfl rfl,
        Measure.Measure.map_comp] at joint
      change Measure.Pi.IsProduct ((QuasiBorel.SFinite.ofProbability
        (QuasiBorel.Probability.product (Space.Types.space τ) (Space.Types.space τ)
          (body (false, input), body (true, input)))).val.map _ _) _
      rw [QuasiBorel.Probability.ofProbability_product]
      have equal : (fun pair key =>
            match key with
            | false => read pair.1
            | true => read pair.2) = finiteEntries (τ := τ) .bool read := by
        funext pair key
        cases key <;> rfl
      erw [Measure.Measure.map_congr_function _ _
        (finiteEntries_measurable (τ := τ) .bool read measurable) equal] at joint
      exact joint.congr_laws fun key => by cases key <;> rfl
  | β, target, Γ, _, τ, .index shape, body, input, read, measurable => by
      let factors : Syntax.Type.Shape.Index shape →
          QuasiBorel.Hom (Space.Types.environment Γ)
            (QuasiBorel.SFinite.object (Space.Types.space τ)) := fun index =>
              QuasiBorel.Hom.comp (QuasiBorel.SFinite.ofProbabilityHom _)
                (Space.Memo.finiteFactor body index)
      let kernels : Syntax.Type.Shape.Index shape →
          Carrier.Kernel.GradedKernel (Measure.Space.discrete Unit) target .prob := fun index =>
            ⟨Measure.Kernel.const _ ((factors index input).val.map read measurable),
              Measure.Kernel.IsSFinite.const _
                (Measure.Measure.SigmaFinite.ofFinite
                  ((QuasiBorel.SFinite.ofProbability_probability (body (index, input))).map read
                    measurable).to_finite).toSFinite,
              fun _ _ => (QuasiBorel.SFinite.ofProbability_probability _).map read measurable⟩
      change Measure.Pi.IsProduct ((QuasiBorel.SFinite.ofProbability
        (QuasiBorel.Probability.map (Space.Tensor.ofEntries shape τ)
          (Space.Tensor.Laws.product .prob shape (Space.Memo.finiteFactor body) input))).val.map _ _) _
      rw [QuasiBorel.SFinite.ofProbability_map, QuasiBorel.SFinite.map_val]
      erw [Measure.Measure.map_comp]
      change Measure.Pi.IsProduct ((QuasiBorel.SFinite.ofProbability
        (Space.Tensor.Laws.product .prob shape (Space.Memo.finiteFactor body) input)).val.map
          (fun tuple index => read (tuple index)) (ProductRead.entries_measurable measurable)) _
      rw [show QuasiBorel.SFinite.ofProbability
            (Space.Tensor.Laws.product .prob shape (Space.Memo.finiteFactor body) input) =
          Space.Tensor.Laws.product .sfin shape factors input
          from Space.Laws.embed_product .prob shape _ input,
        ProductRead.product_entries_read measurable input () shape factors kernels (fun _ => rfl)]
      exact product_isProduct () shape kernels
  | β, target, Γ, _, τ, @Surface.Derived.Memo.FiniteKey.product α δ left right, body, input, read, measurable => by
      let nested : QuasiBorel.Hom (Space.Types.environment (δ :: α :: Γ))
          (Space.Monad.laws .prob (Space.Types.space τ)) :=
        QuasiBorel.Hom.comp body
          { toFun := fun input => ((input.2.1, input.1), input.2.2)
            map_random := fun accepted => ⟨⟨accepted.2.1, accepted.1⟩, accepted.2.2⟩ }
      have joint :=
        (finiteDraw_isProduct left (Space.Memo.finiteDrawValue right nested) input
            (finiteEntries right read) (finiteEntries_measurable right read measurable)).uncurry
          (fun first =>
            finiteDraw_isProduct right nested
              (Space.Comparison.ofAtomic left.key.firstOrder first, input) read measurable)
          (Measure.Space.pi_measurable
            fun (key : α.denote Carrier.Base.base × δ.denote Carrier.Base.base) =>
              Measure.MeasurableMap.comp
                (Measure.Space.coordinate_measurable (fun _ : δ.denote Carrier.Base.base => target)
                  key.2)
                (Measure.Space.coordinate_measurable
                  (fun _ : α.denote Carrier.Base.base =>
                    Measure.Space.pi fun _ : δ.denote Carrier.Base.base => target)
                  key.1))
      rw [Measure.Measure.map_comp] at joint
      exact joint
  | β, target, Γ, _, τ, @Surface.Derived.Memo.FiniteKey.sum α δ left right, body, input, read, measurable => by
      let first := QuasiBorel.Hom.comp body
        (QuasiBorel.Space.productMap (QuasiBorel.Space.inl _ _) (QuasiBorel.Hom.identity _))
      let second := QuasiBorel.Hom.comp body
        (QuasiBorel.Space.productMap (QuasiBorel.Space.inr _ _) (QuasiBorel.Hom.identity _))
      have leftProduct := finiteDraw_isProduct left first input read measurable
      have rightProduct := finiteDraw_isProduct right second input read measurable
      have joint := leftProduct.sum rightProduct (Measure.Space.pi_measurable
          fun (key : α.denote Carrier.Base.base ⊕ δ.denote Carrier.Base.base) => by
            cases key with
            | inl key =>
                exact Measure.MeasurableMap.comp
                  (Measure.Space.coordinate_measurable
                    (fun _ : α.denote Carrier.Base.base => target) key)
                  (Measure.Space.first_measurable
                    (Measure.Space.pi fun _ : α.denote Carrier.Base.base => target)
                    (Measure.Space.pi fun _ : δ.denote Carrier.Base.base => target))
            | inr key =>
                exact Measure.MeasurableMap.comp
                  (Measure.Space.coordinate_measurable
                    (fun _ : δ.denote Carrier.Base.base => target) key)
                  (Measure.Space.second_measurable
                    (Measure.Space.pi fun _ : α.denote Carrier.Base.base => target)
                    (Measure.Space.pi fun _ : δ.denote Carrier.Base.base => target)))
      rw [← ProductRead.product_read (finiteEntries_measurable left read measurable)
          (finiteEntries_measurable right read measurable) _ _
          (Measure.Measure.SigmaFinite.ofFinite rightProduct.probability.to_finite).toSFinite rfl
          rfl,
        Measure.Measure.map_comp] at joint
      change Measure.Pi.IsProduct ((_ : Measure.Measure (Space.Types.space (.product (left.table τ) (right.table τ))).toMeasurable).map
        (fun pair => Sum.elim (finiteEntries left read pair.1) (finiteEntries right read pair.2)) _) _ at joint
      have equal : (fun pair =>
            Sum.elim (finiteEntries left read pair.1) (finiteEntries right read pair.2)) =
          finiteEntries (.sum left right) read := by
        funext pair key
        cases key <;> rfl
      erw [Measure.Measure.map_congr_function _ _
        (finiteEntries_measurable (.sum left right) read measurable) equal] at joint
      change Measure.Pi.IsProduct ((QuasiBorel.SFinite.ofProbability
        (QuasiBorel.Probability.product _ _ (Space.Memo.finiteDrawValue left first input,
          Space.Memo.finiteDrawValue right second input))).val.map _ _) _
      rw [QuasiBorel.Probability.ofProbability_product]
      exact joint.congr_laws fun key => by cases key <;> rfl

/-- Finite memoization has the full product law on its first-order carrier. -/
@[trust_claim] theorem finiteMemValue_isProduct {Γ : Syntax.Core.Ctx} {key τ : Syntax.Type.Ty}
    (finite : Surface.Derived.Memo.FiniteKey key) (result : Syntax.FirstOrder τ)
    (body : QuasiBorel.Hom (Space.Types.environment (key :: Γ))
      (Space.Monad.laws .prob (Space.Types.space τ)))
    (input : (Space.Types.environment Γ).Carrier) :
    Measure.Pi.IsProduct
      (Values.lawMeasure .prob (.memo finite.key result)
        (Space.Memo.finiteMemValue finite body input))
      (fun point =>
        Values.lawMeasure .prob result
          (body (Space.Comparison.ofAtomic finite.key.firstOrder point, input))) := by
  rw [Values.lawMeasure_eq, Space.Memo.finiteMemValue, QuasiBorel.Hom.comp_apply]
  erw [Space.Laws.embed_map .prob (Space.Memo.finiteLookup (τ := τ) finite) (Space.Memo.finiteDrawValue finite body input),
    QuasiBorel.SFinite.map_val, Measure.Measure.map_comp]
  exact (finiteDraw_isProduct finite body input (Space.Comparison.toAtomic result)
      (Values.toAtomic_measurable result)).congr_laws
    fun point => (Values.lawMeasure_eq .prob result _).symm

private theorem lawMeasure_prob_injective {τ : Syntax.Type.Ty} (result : Syntax.FirstOrder τ)
    {first second : QuasiBorel.Probability.Law (Space.Types.space τ)}
    (equal : Values.lawMeasure .prob result first = Values.lawMeasure .prob result second) :
    first = second := by
  have giry : QuasiBorel.Probability.StandardBorel.toGiry result.standardBorel
        (QuasiBorel.Probability.map (Space.Comparison.toAtomic result) first) =
      QuasiBorel.Probability.StandardBorel.toGiry result.standardBorel
        (QuasiBorel.Probability.map (Space.Comparison.toAtomic result) second) := Subtype.ext equal
  have mapped := congrArg (QuasiBorel.Probability.StandardBorel.ofGiry result.standardBorel) giry
  rw [QuasiBorel.Probability.StandardBorel.ofGiry_toGiry,
    QuasiBorel.Probability.StandardBorel.ofGiry_toGiry] at mapped
  have inverse : QuasiBorel.Hom.comp (Space.Comparison.ofAtomic result)
        (Space.Comparison.toAtomic result) = QuasiBorel.Hom.identity _ :=
    QuasiBorel.Hom.ext (Space.Comparison.ofAtomic_toAtomic result)
  have back := congrArg (QuasiBorel.Probability.map (Space.Comparison.ofAtomic result)).toFun mapped
  change (QuasiBorel.Hom.comp (QuasiBorel.Probability.map (Space.Comparison.ofAtomic result))
    (QuasiBorel.Probability.map (Space.Comparison.toAtomic result))) first =
      (QuasiBorel.Hom.comp (QuasiBorel.Probability.map (Space.Comparison.ofAtomic result))
        (QuasiBorel.Probability.map (Space.Comparison.toAtomic result))) second at back
  rw [← QuasiBorel.Probability.map_comp, inverse, QuasiBorel.Probability.map_id] at back
  exact back

/-- The complete product law identifies finite memo with countable memo.

`finite` supplies a finite enumeration of the memo keys, and `result` says
that each stored value has a first-order measurable carrier. The probability
kernel `body` assigns a distribution to each key and outer environment.
Both sides return the law of a function whose entries are drawn independently
from those distributions. The equality identifies the finite table construction
with the countable product construction at every outer environment. -/
@[trust_claim] theorem finiteMemValue_eq_memValue {Γ : Syntax.Core.Ctx} {key τ : Syntax.Type.Ty}
    (finite : Surface.Derived.Memo.FiniteKey key) (result : Syntax.FirstOrder τ)
    (body : QuasiBorel.Hom (Space.Types.environment (key :: Γ))
      (Space.Monad.laws .prob (Space.Types.space τ))) :
    Space.Memo.finiteMemValue finite body = Space.Countable.memValue finite.key result body :=
  QuasiBorel.Hom.ext fun input =>
    lawMeasure_prob_injective (.memo finite.key result)
      (Measure.Pi.IsProduct.ext (finiteMemValue_isProduct finite result body input)
        (Space.Countable.memValue_isProduct finite.key result body input))

/-- The selected meaning recovers every existing first-order memo law. -/
@[trust_claim] theorem selectedMemValue_firstOrder {Γ : Syntax.Core.Ctx} {key τ : Syntax.Type.Ty}
    (keyEvidence : Syntax.Core.Key key) (evidence : Space.Memo.MemoResult keyEvidence τ)
    (body : QuasiBorel.Hom (Space.Types.environment (key :: Γ))
      (Space.Monad.laws .prob (Space.Types.space τ)))
    (firstOrder : Syntax.FirstOrder τ) :
    Space.Memo.selectedMemValue keyEvidence evidence body =
      Space.Countable.memValue keyEvidence firstOrder body := by
  unfold Space.Memo.selectedMemValue
  split
  · rename_i finite found
    have same := Space.Memo.finiteKey?_sound keyEvidence finite found
    cases same
    exact finiteMemValue_eq_memValue finite firstOrder body
  · rfl

/-- Any first-order reading of the selected memoizer over a parameter space has
the product law of its body's laws at the keys. -/
@[trust_claim] theorem selectedMemValue_isProduct
    {parameter : QuasiBorel.Space Space.Types.randomSource} {key τ : Syntax.Type.Ty}
    (keyEvidence : Syntax.Core.Key key) (evidence : Space.Memo.MemoResult keyEvidence τ)
    (body : QuasiBorel.Hom (QuasiBorel.Space.product (Space.Types.space key) parameter)
      (Space.Monad.laws .prob (Space.Types.space τ)))
    (result : Syntax.FirstOrder (.arrow key τ)) (point : parameter.Carrier) :
    Measure.Pi.IsProduct
      (Values.lawMeasure .prob result
        (Space.Memo.selectedMemValue keyEvidence evidence body point))
      fun value =>
        Values.lawMeasure .prob result.memo_result
          (body (Space.Comparison.ofAtomic keyEvidence.firstOrder value, point)) := by
  let held : QuasiBorel.Hom (Space.Types.environment (key :: []))
      (Space.Monad.laws .prob (Space.Types.space τ)) :=
    QuasiBorel.Hom.comp body
      (QuasiBorel.Space.productMap (QuasiBorel.Hom.identity _)
        (QuasiBorel.Hom.constant _ _ point))
  have same : Space.Memo.selectedMemValue keyEvidence evidence body point =
      Space.Countable.memValue keyEvidence result.memo_result held () :=
    (Space.Memo.selectedMemValue_congr_at (rightInput := ()) keyEvidence evidence
        body held fun _ => rfl).trans
      (congrArg (fun value => QuasiBorel.Hom.toFun value ())
        (selectedMemValue_firstOrder keyEvidence evidence held result.memo_result))
  rw [same]
  exact Space.Countable.memValue_isProduct keyEvidence result.memo_result held ()

end RePPL.Ch.Meaning.FirstOrder.MemoProduct
