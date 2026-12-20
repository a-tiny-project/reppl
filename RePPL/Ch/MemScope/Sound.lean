module

public import RePPL.Ch.MemScope.Rules

/-!
# The cache theorem

`Frag.related` is the fundamental lemma: each constructor of the fragment is
related by its own rule, from its children's. `cache_sound` is its observation:
over a data context, at a data result, the cache's law with its heap hidden is the
source's law, with no premise about the program beyond its `Frag` derivation.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.MemScope.Sound

open Probability Probability.QuasiBorel

section Values

variable {P : Space Meaning.Space.Types.randomSource}

theorem pair_rule {left right : Syntax.Type.Ty} (firstCache : Hom P (Cache (Cache.CV left)))
    (secondCache : Hom P (Cache (Cache.CV right))) (point : P.Carrier) (state : World.St)
    (first : Hom (World.Omega state.world) (Meaning.Space.Types.space left))
    (second : Hom (World.Omega state.world) (Meaning.Space.Types.space right))
    (firstHeld : Relation.Comp (Relation.V left) state
      (Hom.comp (SFinite.unit (Meaning.Space.Types.space left)) first) (firstCache point))
    (secondHeld : ∀ (later : World.St) (order : World.Le state later),
      Relation.Comp (Relation.V right) later
        (Hom.comp (SFinite.unit (Meaning.Space.Types.space right))
          (Hom.comp second order.extension.proj))
        (secondCache point)) :
    Relation.Comp (Relation.V (.product left right)) state
      (Hom.comp (SFinite.unit (Meaning.Space.Types.space (.product left right)))
        (Space.pair first second))
      (Cache.cbind firstCache (Fragment.pairNext secondCache) point) := by
  let target : Hom (World.Omega state.world)
      (SFinite.object (Meaning.Space.Types.space (.product left right))) :=
    Hom.comp (SFinite.unit (Meaning.Space.Types.space (.product left right)))
      (Space.pair first second)
  let body : Hom (Space.product (World.Omega state.world) (Meaning.Space.Types.space left))
      (SFinite.object (Meaning.Space.Types.space (.product left right))) :=
    Hom.comp (SFinite.unit (Meaning.Space.Types.space (.product left right)))
      (Space.pair (Space.second (World.Omega state.world) (Meaning.Space.Types.space left))
        (Hom.comp second (Space.first (World.Omega state.world) (Meaning.Space.Types.space left))))
  refine Relation.Comp.vbind (related := Relation.V left)
    (further := Relation.V (.product left right)) firstCache (Fragment.pairNext secondCache) point
    firstHeld target body (fun _ => rfl) ?_
  intro later order input given inputHeld
  let target' : Hom (World.Omega later.world)
      (SFinite.object (Meaning.Space.Types.space (.product left right))) :=
    Hom.comp body (Space.pair order.extension.proj input)
  let body' : Hom (Space.product (World.Omega later.world) (Meaning.Space.Types.space right))
      (SFinite.object (Meaning.Space.Types.space (.product left right))) :=
    Hom.comp (SFinite.unit (Meaning.Space.Types.space (.product left right)))
      (Space.pair
        (Hom.comp input (Space.first (World.Omega later.world) (Meaning.Space.Types.space right)))
        (Space.second (World.Omega later.world) (Meaning.Space.Types.space right)))
  refine Relation.Comp.vbind (related := Relation.V right)
    (further := Relation.V (.product left right))
    (Hom.comp secondCache (Space.first P (Cache.CV left)))
    (Cache.cunit (Fragment.pairLast P (Cache.CV left) (Cache.CV right))) (point, given)
    (secondHeld later order) target' body' (fun _ => rfl) ?_
  intro after order' input' given' inputHeld'
  have pairHeld : Relation.V (.product left right) after
      (Space.pair (Hom.comp input order'.extension.proj) input') (given, given') :=
    ⟨Relation.V.mono left order' inputHeld, inputHeld'⟩
  exact Relation.Comp.cunit (related := Relation.V (.product left right))
    (value := Space.pair (Hom.comp input order'.extension.proj) input')
    (Fragment.pairLast P (Cache.CV left) (Cache.CV right)) ((point, given), given') pairHeld

theorem projectFirst_rule {left right : Syntax.Type.Ty}
    (childCache : Hom P (Cache (Cache.CV (.product left right)))) (point : P.Carrier)
    (state : World.St)
    (child : Hom (World.Omega state.world) (Meaning.Space.Types.space (.product left right)))
    (held : Relation.Comp (Relation.V (.product left right)) state
      (Hom.comp (SFinite.unit (Meaning.Space.Types.space (.product left right))) child)
      (childCache point)) :
    Relation.Comp (Relation.V left) state
      (Hom.comp (SFinite.unit (Meaning.Space.Types.space left))
        (Hom.comp (Space.first (Meaning.Space.Types.space left) (Meaning.Space.Types.space right))
          child))
      (Cache.cbind childCache (Cache.cunit (Fragment.takeFirst P left right)) point) := by
  let body : Hom
      (Space.product (World.Omega state.world) (Meaning.Space.Types.space (.product left right)))
      (SFinite.object (Meaning.Space.Types.space left)) :=
    Hom.comp (SFinite.unit (Meaning.Space.Types.space left))
      (Hom.comp (Space.first (Meaning.Space.Types.space left) (Meaning.Space.Types.space right))
        (Space.second (World.Omega state.world) (Meaning.Space.Types.space (.product left right))))
  refine Relation.Comp.vbind (related := Relation.V (.product left right))
    (further := Relation.V left) childCache (Cache.cunit (Fragment.takeFirst P left right)) point
    held
    (Hom.comp (SFinite.unit (Meaning.Space.Types.space left))
      (Hom.comp (Space.first (Meaning.Space.Types.space left) (Meaning.Space.Types.space right))
        child))
    body (fun _ => rfl) ?_
  intro later order input given inputHeld
  exact Relation.Comp.cunit (related := Relation.V left)
    (value := Hom.comp
      (Space.first (Meaning.Space.Types.space left) (Meaning.Space.Types.space right)) input)
    (Fragment.takeFirst P left right) (point, given) inputHeld.1

theorem projectSecond_rule {left right : Syntax.Type.Ty}
    (childCache : Hom P (Cache (Cache.CV (.product left right)))) (point : P.Carrier)
    (state : World.St)
    (child : Hom (World.Omega state.world) (Meaning.Space.Types.space (.product left right)))
    (held : Relation.Comp (Relation.V (.product left right)) state
      (Hom.comp (SFinite.unit (Meaning.Space.Types.space (.product left right))) child)
      (childCache point)) :
    Relation.Comp (Relation.V right) state
      (Hom.comp (SFinite.unit (Meaning.Space.Types.space right))
        (Hom.comp (Space.second (Meaning.Space.Types.space left) (Meaning.Space.Types.space right))
          child))
      (Cache.cbind childCache (Cache.cunit (Fragment.takeSecond P left right)) point) := by
  let body : Hom
      (Space.product (World.Omega state.world) (Meaning.Space.Types.space (.product left right)))
      (SFinite.object (Meaning.Space.Types.space right)) :=
    Hom.comp (SFinite.unit (Meaning.Space.Types.space right))
      (Hom.comp (Space.second (Meaning.Space.Types.space left) (Meaning.Space.Types.space right))
        (Space.second (World.Omega state.world) (Meaning.Space.Types.space (.product left right))))
  refine Relation.Comp.vbind (related := Relation.V (.product left right))
    (further := Relation.V right) childCache (Cache.cunit (Fragment.takeSecond P left right)) point
    held
    (Hom.comp (SFinite.unit (Meaning.Space.Types.space right))
      (Hom.comp (Space.second (Meaning.Space.Types.space left) (Meaning.Space.Types.space right))
        child))
    body (fun _ => rfl) ?_
  intro later order input given inputHeld
  exact Relation.Comp.cunit (related := Relation.V right)
    (value := Hom.comp
      (Space.second (Meaning.Space.Types.space left) (Meaning.Space.Types.space right)) input)
    (Fragment.takeSecond P left right) (point, given) inputHeld.2

/-- The source's call, as a value of the function and the argument. -/
noncomputable abbrev callValue {X : Space Meaning.Space.Types.randomSource}
    {argument result : Syntax.Type.Ty}
    (function : Hom X (Meaning.Space.Types.space (.arrow argument result)))
    (input : Hom X (Meaning.Space.Types.space argument)) :
    Hom X (Meaning.Space.Types.space result) :=
  Hom.comp (Space.evaluate (Meaning.Space.Types.space argument) (Meaning.Space.Types.space result))
    (Space.pair function input)

theorem app_rule {argument result : Syntax.Type.Ty}
    (functionCache : Hom P (Cache (Cache.CV (.arrow argument result))))
    (inputCache : Hom P (Cache (Cache.CV argument))) (point : P.Carrier) (state : World.St)
    (function : Hom (World.Omega state.world) (Meaning.Space.Types.space (.arrow argument result)))
    (input : Hom (World.Omega state.world) (Meaning.Space.Types.space argument))
    (functionHeld : Relation.Comp (Relation.V (.arrow argument result)) state
      (Hom.comp (SFinite.unit (Meaning.Space.Types.space (.arrow argument result))) function)
      (functionCache point))
    (inputHeld : ∀ (later : World.St) (order : World.Le state later),
      Relation.Comp (Relation.V argument) later
        (Hom.comp (SFinite.unit (Meaning.Space.Types.space argument))
          (Hom.comp input order.extension.proj))
        (inputCache point)) :
    Relation.Comp (Relation.V result) state
      (Hom.comp (SFinite.unit (Meaning.Space.Types.space result)) (callValue function input))
      (Cache.cbind functionCache (Fragment.callNext inputCache) point) := by
  let body : Hom
      (Space.product (World.Omega state.world) (Meaning.Space.Types.space (.arrow argument result)))
      (SFinite.object (Meaning.Space.Types.space result)) :=
    Hom.comp (SFinite.unit (Meaning.Space.Types.space result))
      (callValue
        (Space.second (World.Omega state.world)
          (Meaning.Space.Types.space (.arrow argument result)))
        (Hom.comp input
          (Space.first (World.Omega state.world)
            (Meaning.Space.Types.space (.arrow argument result)))))
  refine Relation.Comp.vbind (related := Relation.V (.arrow argument result))
    (further := Relation.V result) functionCache (Fragment.callNext inputCache) point functionHeld
    (Hom.comp (SFinite.unit (Meaning.Space.Types.space result)) (callValue function input)) body
    (fun _ => rfl) ?_
  intro later order called image calledHeld
  let body' : Hom (Space.product (World.Omega later.world) (Meaning.Space.Types.space argument))
      (SFinite.object (Meaning.Space.Types.space result)) :=
    Hom.comp (SFinite.unit (Meaning.Space.Types.space result))
      (callValue
        (Hom.comp called
          (Space.first (World.Omega later.world) (Meaning.Space.Types.space argument)))
        (Space.second (World.Omega later.world) (Meaning.Space.Types.space argument)))
  refine Relation.Comp.vbind (related := Relation.V argument) (further := Relation.V result)
    (Hom.comp inputCache (Space.first P (Cache.CV (.arrow argument result))))
    (Fragment.callLast P argument result) (point, image) (inputHeld later order)
    (Hom.comp body (Space.pair order.extension.proj called)) body' (fun _ => rfl) ?_
  intro after order' given image' givenHeld
  exact calledHeld after order' given image' givenHeld

/-- The source's conditional, as a value. -/
theorem branch_cond {X Y : Space Meaning.Space.Types.randomSource}
    (test : Hom X (Meaning.Space.Types.space .bool)) (yes no : Hom X Y) (point : X.Carrier) :
    Table.branch test yes no point = cond (test point) (yes point) (no point) := by
  have split : ∀ tag : Bool,
      test point = tag → Table.branch test yes no point = cond tag (yes point) (no point) := by
    intro tag same
    cases tag
    · exact Table.branch_false (by rw [same]; exact Bool.false_ne_true)
    · exact Table.branch_true same
  exact split _ rfl

theorem ite_rule {ty : Syntax.Type.Ty} (conditionCache : Hom P (Cache (Cache.CV .bool)))
    (yes no : Hom P (Cache (Cache.CV ty))) (point : P.Carrier) (state : World.St)
    (condition : Hom (World.Omega state.world) (Meaning.Space.Types.space .bool))
    (first second : Hom (World.Omega state.world) (Meaning.Space.Types.space ty))
    (conditionHeld : Relation.Comp (Relation.V .bool) state
      (Hom.comp (SFinite.unit (Meaning.Space.Types.space .bool)) condition) (conditionCache point))
    (yesHeld : ∀ (later : World.St) (order : World.Le state later),
      Relation.Comp (Relation.V ty) later
        (Hom.comp (SFinite.unit (Meaning.Space.Types.space ty))
          (Hom.comp first order.extension.proj))
        (yes point))
    (noHeld : ∀ (later : World.St) (order : World.Le state later),
      Relation.Comp (Relation.V ty) later
        (Hom.comp (SFinite.unit (Meaning.Space.Types.space ty))
          (Hom.comp second order.extension.proj))
        (no point)) :
    Relation.Comp (Relation.V ty) state
      (Hom.comp (SFinite.unit (Meaning.Space.Types.space ty)) (Table.branch condition first second))
      (Cache.cbind conditionCache (Fragment.choiceNext yes no) point) := by
  let chosen : Hom (Space.product (World.Omega state.world) (Meaning.Space.Types.space .bool))
      (Meaning.Space.Types.space ty) :=
    Table.branch (Space.second (World.Omega state.world) (Meaning.Space.Types.space .bool))
      (Hom.comp first (Space.first (World.Omega state.world) (Meaning.Space.Types.space .bool)))
      (Hom.comp second (Space.first (World.Omega state.world) (Meaning.Space.Types.space .bool)))
  refine Relation.Comp.vbind (related := Relation.V .bool) (further := Relation.V ty) conditionCache
    (Fragment.choiceNext yes no) point conditionHeld
    (Hom.comp (SFinite.unit (Meaning.Space.Types.space ty)) (Table.branch condition first second))
    (Hom.comp (SFinite.unit (Meaning.Space.Types.space ty)) chosen) (fun _ => rfl) ?_
  intro later order input given inputHeld
  have fixed : Relation.Fixed later input given := inputHeld
  cases given
  · have cached : Fragment.choiceNext yes no (point, false) = no point :=
      Table.branch_false (test := Space.second P (Cache.CV .bool)) Bool.false_ne_true
    rw [cached]
    refine Relation.Comp.congr_overlay (noHeld later order) fun other => ?_
    refine congrArg (SFinite.pure (Meaning.Space.Types.space ty)) (Eq.symm ?_)
    exact Table.branch_false
      (test := Space.second (World.Omega state.world) (Meaning.Space.Types.space .bool))
      (show input _ ≠ true by rw [fixed other]; exact Bool.false_ne_true)
  · have cached : Fragment.choiceNext yes no (point, true) = yes point :=
      Table.branch_true (test := Space.second P (Cache.CV .bool)) rfl
    rw [cached]
    refine Relation.Comp.congr_overlay (yesHeld later order) fun other => ?_
    refine congrArg (SFinite.pure (Meaning.Space.Types.space ty)) (Eq.symm ?_)
    exact Table.branch_true
      (test := Space.second (World.Omega state.world) (Meaning.Space.Types.space .bool))
      (fixed other)

theorem lam_rule {argument result : Syntax.Type.Ty}
    (bodyCache : Hom (Space.product (Cache.CV argument) P) (Cache (Cache.CV result)))
    (point : P.Carrier) (state : World.St)
    (function : Hom (World.Omega state.world) (Meaning.Space.Types.space (.arrow argument result)))
    (bodyHeld : ∀ (later : World.St) (order : World.Le state later)
      (input : Hom (World.Omega later.world) (Meaning.Space.Types.space argument))
      (given : (Cache.CV argument).Carrier),
      Relation.V argument later input given →
        Relation.Comp (Relation.V result) later
          (Hom.comp (SFinite.unit (Meaning.Space.Types.space result))
            (callValue (Hom.comp function order.extension.proj) input))
          (bodyCache (given, point))) :
    Relation.Comp (Relation.V (.arrow argument result)) state
      (Hom.comp (SFinite.unit (Meaning.Space.Types.space (.arrow argument result))) function)
      (Cache.cunit (Space.curry (Hom.comp bodyCache (Space.swap P (Cache.CV argument)))) point) :=
  Relation.Comp.cunit (related := Relation.V (.arrow argument result)) (value := function)
    (Space.curry (Hom.comp bodyCache (Space.swap P (Cache.CV argument)))) point bodyHeld

theorem thunk_rule {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (bodyCache : Hom P (Cache (Cache.CV result))) (point : P.Carrier) (state : World.St)
    (suspended : Hom (World.Omega state.world) (Meaning.Space.Types.space (.thunk grade result)))
    (bodyHeld : ∀ (later : World.St) (order : World.Le state later),
      Relation.Comp (Relation.V result) later
        (Hom.comp (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space result))
          (Hom.comp suspended order.extension.proj))
        (bodyCache point)) :
    Relation.Comp (Relation.V (.thunk grade result)) state
      (Hom.comp (SFinite.unit (Meaning.Space.Types.space (.thunk grade result))) suspended)
      (Cache.cunit bodyCache point) :=
  Relation.Comp.cunit (related := Relation.V (.thunk grade result)) (value := suspended) bodyCache
    point bodyHeld

theorem force_rule {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (childCache : Hom P (Cache (Cache.CV (.thunk grade result)))) (point : P.Carrier)
    (state : World.St)
    (suspended : Hom (World.Omega state.world) (Meaning.Space.Types.space (.thunk grade result)))
    (held : Relation.Comp (Relation.V (.thunk grade result)) state
      (Hom.comp (SFinite.unit (Meaning.Space.Types.space (.thunk grade result))) suspended)
      (childCache point)) :
    Relation.Comp (Relation.V result) state
      (Hom.comp (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space result)) suspended)
      (Cache.cbind childCache (Space.second P (Cache.CV (.thunk grade result))) point) := by
  let body : Hom
      (Space.product (World.Omega state.world) (Meaning.Space.Types.space (.thunk grade result)))
      (SFinite.object (Meaning.Space.Types.space result)) :=
    Hom.comp (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space result))
      (Space.second (World.Omega state.world) (Meaning.Space.Types.space (.thunk grade result)))
  refine Relation.Comp.vbind (related := Relation.V (.thunk grade result))
    (further := Relation.V result) childCache (Space.second P (Cache.CV (.thunk grade result)))
    point held
    (Hom.comp (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space result)) suspended)
    body (fun _ => rfl) ?_
  intro later order input image inputHeld
  exact inputHeld later (World.Le.refl later)

theorem score_rule (weightCache : Hom P (Cache (Cache.CV (.real .nonneg)))) (point : P.Carrier)
    (state : World.St)
    (weight : Hom (World.Omega state.world) (Meaning.Space.Types.space (.real .nonneg)))
    (held : Relation.Comp (Relation.V (.real .nonneg)) state
      (Hom.comp (SFinite.unit (Meaning.Space.Types.space (.real .nonneg))) weight)
      (weightCache point)) :
    Relation.Comp (Relation.V .unit) state (Hom.comp Meaning.Space.Primitive.scoreValue weight)
      (Cache.cbind weightCache
        (Hom.comp Fragment.scoreCache (Space.second P (Cache.CV (.real .nonneg)))) point) := by
  let body : Hom
      (Space.product (World.Omega state.world) (Meaning.Space.Types.space (.real .nonneg)))
      (SFinite.object (Meaning.Space.Types.space .unit)) :=
    Hom.comp Meaning.Space.Primitive.scoreValue
      (Space.second (World.Omega state.world) (Meaning.Space.Types.space (.real .nonneg)))
  refine Relation.Comp.vbind (related := Relation.V (.real .nonneg)) (further := Relation.V .unit)
    weightCache (Hom.comp Fragment.scoreCache (Space.second P (Cache.CV (.real .nonneg)))) point
    held (Hom.comp Meaning.Space.Primitive.scoreValue weight) body (fun _ => rfl) ?_
  intro later order input given inputHeld
  have fixed : Relation.Fixed later input given := inputHeld
  refine Relation.Comp.sample .unit trivial later
    (Hom.comp body (Space.pair order.extension.proj input))
    (Meaning.Space.Primitive.scoreValue given) (Fragment.scoreCache given)
    (fun other => congrArg Meaning.Space.Primitive.scoreValue (fixed other)) ?_
  exact (SFinite.bindContext_apply
    (Hom.comp Meaning.Space.Primitive.scoreValue
      (Space.first (Meaning.Space.Types.space (.real .nonneg)) Cache.Heap))
    (Hom.comp (SFinite.unit (Space.product (Cache.CV .unit) Cache.Heap))
      (Space.pair (Space.second _ _) (Hom.comp (Space.second _ _) (Space.first _ _))))
    (given, later.heap))

theorem sampleCache_apply {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty} (data : Cache.Data ty)
    (law : Hom P (Meaning.Space.Monad.laws grade (Meaning.Space.Types.space ty)))
    (point : P.Carrier) (heap : Cache.Heap.Carrier) :
    Fragment.sampleCache data law point heap =
      SFinite.map
        (Space.pair (Cache.ofSpace data)
          (Hom.constant (Meaning.Space.Types.space ty) Cache.Heap heap))
        (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty) (law point)) :=
  SFinite.bindContext_apply
    (Hom.comp (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty))
      (Hom.comp law (Space.first P Cache.Heap)))
    (Hom.comp (SFinite.unit (Space.product (Cache.CV ty) Cache.Heap))
      (Space.pair
        (Hom.comp (Cache.ofSpace data)
          (Space.second (Space.product P Cache.Heap) (Meaning.Space.Types.space ty)))
        (Hom.comp (Space.second P Cache.Heap)
          (Space.first (Space.product P Cache.Heap) (Meaning.Space.Types.space ty)))))
    (point, heap)

/-- The source's fold, as a value of its list, step and initial value. -/
noncomputable def foldSource (element result : Syntax.Type.Ty) :
    Hom
      (Space.product (Meaning.Space.Types.space (.list element))
        (Space.product (Meaning.Space.Types.space (.arrow element (.arrow result result)))
          (Meaning.Space.Types.space result)))
      (Meaning.Space.Types.space result) :=
  Meaning.FirstOrder.List.foldHom (Space.second _ _) (Rules.foldValueStep (Space.first _ _))

/-- The source's fold in context. -/
noncomputable def foldValue {X : Space Meaning.Space.Types.randomSource}
    {element result : Syntax.Type.Ty} (values : Hom X (Meaning.Space.Types.space (.list element)))
    (step : Hom X (Meaning.Space.Types.space (.arrow element (.arrow result result))))
    (initial : Hom X (Meaning.Space.Types.space result)) :
    Hom X (Meaning.Space.Types.space result) :=
  Hom.comp (foldSource element result) (Space.pair values (Space.pair step initial))

theorem foldValue_apply {X : Space Meaning.Space.Types.randomSource}
    {element result : Syntax.Type.Ty} (values : Hom X (Meaning.Space.Types.space (.list element)))
    (step : Hom X (Meaning.Space.Types.space (.arrow element (.arrow result result))))
    (initial : Hom X (Meaning.Space.Types.space result)) (point : X.Carrier) :
    foldValue values step initial point =
      (Meaning.FirstOrder.List.decode (values point)).foldr (fun head rest => step point head rest)
        (initial point) :=
  Meaning.FirstOrder.List.foldHom_apply _ _ _ _

/-- The fold rule at a bound list: a list the cache holds is the source's list. -/
theorem foldLast_rule {element result : Syntax.Type.Ty} (elementData : Cache.Data element)
    (point : P.Carrier) (firstImage : (Cache.CV (.arrow element (.arrow result result))).Carrier)
    (secondImage : (Cache.CV result).Carrier) (state : World.St)
    (step : Hom (World.Omega state.world)
      (Meaning.Space.Types.space (.arrow element (.arrow result result))))
    (initial : Hom (World.Omega state.world) (Meaning.Space.Types.space result))
    (stepHeld : Relation.V (.arrow element (.arrow result result)) state step firstImage)
    (initialHeld : Relation.V result state initial secondImage)
    (values : Hom (World.Omega state.world) (Meaning.Space.Types.space (.list element)))
    (given : (Cache.CV (.list element)).Carrier) (fixed : Relation.Fixed state values given) :
    Relation.Comp (Relation.V result) state
      (Hom.comp (SFinite.unit (Meaning.Space.Types.space result)) (foldValue values step initial))
      (Fragment.foldLast P elementData (((point, firstImage), secondImage), given)) := by
  let bound := Space.product (Space.product P (Cache.CV (.arrow element (.arrow result result))))
    (Cache.CV result)
  let stepAt : Hom bound (Cache.CV (.arrow element (.arrow result result))) := Hom.comp
    (Space.second P (Cache.CV (.arrow element (.arrow result result))))
    (Space.first (Space.product P (Cache.CV (.arrow element (.arrow result result))))
      (Cache.CV result))
  let initialAt : Hom bound (Cache.CV result) := Space.second
    (Space.product P (Cache.CV (.arrow element (.arrow result result)))) (Cache.CV result)
  have rule := Rules.fold_related elementData stepAt initialAt ((point, firstImage), secondImage)
    state step initial stepHeld initialHeld (Meaning.FirstOrder.List.decode given)
  have cached : Fragment.foldLast P elementData (((point, firstImage), secondImage), given) =
      List.foldr
        (fun head rest =>
          Fragment.foldStep elementData stepAt (head, rest, ((point, firstImage), secondImage)))
        (Cache.cunit initialAt ((point, firstImage), secondImage))
        (Meaning.FirstOrder.List.decode given) :=
    Meaning.FirstOrder.List.foldHom_apply (Cache.cunit initialAt)
      (Fragment.foldStep elementData stepAt) given ((point, firstImage), secondImage)
  rw [cached]
  refine Relation.Comp.congr_overlay rule fun other =>
    congrArg (SFinite.pure (Meaning.Space.Types.space result)) ?_
  refine (Space.listFoldAt_apply initial (Rules.foldValueStep step)
      (Meaning.FirstOrder.List.decode given) _).trans
    ?_
  refine Eq.trans ?_ (foldValue_apply values step initial _).symm
  rw [fixed other]
  rfl

theorem fold_rule {element result : Syntax.Type.Ty} (elementData : Cache.Data element)
    (stepCache : Hom P (Cache (Cache.CV (.arrow element (.arrow result result)))))
    (initialCache : Hom P (Cache (Cache.CV result)))
    (valuesCache : Hom P (Cache (Cache.CV (.list element)))) (point : P.Carrier) (state : World.St)
    (step : Hom (World.Omega state.world)
      (Meaning.Space.Types.space (.arrow element (.arrow result result))))
    (initial : Hom (World.Omega state.world) (Meaning.Space.Types.space result))
    (values : Hom (World.Omega state.world) (Meaning.Space.Types.space (.list element)))
    (stepHeld : Relation.Comp (Relation.V (.arrow element (.arrow result result))) state
      (Hom.comp (SFinite.unit (Meaning.Space.Types.space (.arrow element (.arrow result result))))
        step)
      (stepCache point))
    (initialHeld : ∀ (later : World.St) (order : World.Le state later),
      Relation.Comp (Relation.V result) later
        (Hom.comp (SFinite.unit (Meaning.Space.Types.space result))
          (Hom.comp initial order.extension.proj))
        (initialCache point))
    (valuesHeld : ∀ (later : World.St) (order : World.Le state later) (after : World.St)
      (order' : World.Le later after),
      Relation.Comp (Relation.V (.list element)) after
        (Hom.comp (SFinite.unit (Meaning.Space.Types.space (.list element)))
          (Hom.comp (Hom.comp values order.extension.proj) order'.extension.proj))
        (valuesCache point)) :
    Relation.Comp (Relation.V result) state
      (Hom.comp (SFinite.unit (Meaning.Space.Types.space result)) (foldValue values step initial))
      (Cache.cbind stepCache (Fragment.foldAfterStep elementData initialCache valuesCache)
        point) := by
  let stepTy : Syntax.Type.Ty := .arrow element (.arrow result result)
  let body : Hom (Space.product (World.Omega state.world) (Meaning.Space.Types.space stepTy))
      (SFinite.object (Meaning.Space.Types.space result)) :=
    Hom.comp (SFinite.unit (Meaning.Space.Types.space result))
      (foldValue
        (Hom.comp values (Space.first (World.Omega state.world) (Meaning.Space.Types.space stepTy)))
        (Space.second (World.Omega state.world) (Meaning.Space.Types.space stepTy))
        (Hom.comp initial
          (Space.first (World.Omega state.world) (Meaning.Space.Types.space stepTy))))
  refine Relation.Comp.vbind (related := Relation.V stepTy) (further := Relation.V result) stepCache
    (Fragment.foldAfterStep elementData initialCache valuesCache) point stepHeld
    (Hom.comp (SFinite.unit (Meaning.Space.Types.space result)) (foldValue values step initial))
    body (fun _ => rfl) ?_
  intro later order stepped stepImage steppedHeld
  let body' : Hom (Space.product (World.Omega later.world) (Meaning.Space.Types.space result))
      (SFinite.object (Meaning.Space.Types.space result)) :=
    Hom.comp (SFinite.unit (Meaning.Space.Types.space result))
      (foldValue
        (Hom.comp (Hom.comp values order.extension.proj)
          (Space.first (World.Omega later.world) (Meaning.Space.Types.space result)))
        (Hom.comp stepped
          (Space.first (World.Omega later.world) (Meaning.Space.Types.space result)))
        (Space.second (World.Omega later.world) (Meaning.Space.Types.space result)))
  refine Relation.Comp.vbind (related := Relation.V result) (further := Relation.V result)
    (Hom.comp initialCache (Space.first P (Cache.CV stepTy)))
    (Fragment.foldAfterInitial elementData valuesCache) (point, stepImage) (initialHeld later order)
    (Hom.comp body (Space.pair order.extension.proj stepped)) body' (fun _ => rfl) ?_
  intro after order' started startImage startedHeld
  let body'' : Hom
      (Space.product (World.Omega after.world) (Meaning.Space.Types.space (.list element)))
      (SFinite.object (Meaning.Space.Types.space result)) :=
    Hom.comp (SFinite.unit (Meaning.Space.Types.space result))
      (foldValue
        (Space.second (World.Omega after.world) (Meaning.Space.Types.space (.list element)))
        (Hom.comp (Hom.comp stepped order'.extension.proj)
          (Space.first (World.Omega after.world) (Meaning.Space.Types.space (.list element))))
        (Hom.comp started
          (Space.first (World.Omega after.world) (Meaning.Space.Types.space (.list element)))))
  refine Relation.Comp.vbind (related := Relation.V (.list element)) (further := Relation.V result)
    (Hom.comp valuesCache
      (Hom.comp (Space.first P (Cache.CV stepTy))
        (Space.first (Space.product P (Cache.CV stepTy)) (Cache.CV result))))
    (Fragment.foldLast P elementData) ((point, stepImage), startImage)
    (valuesHeld later order after order')
    (Hom.comp body' (Space.pair order'.extension.proj started)) body'' (fun _ => rfl) ?_
  intro last order'' list given listHeld
  exact foldLast_rule elementData point stepImage startImage last
    (Hom.comp (Hom.comp stepped order'.extension.proj) order''.extension.proj)
    (Hom.comp started order''.extension.proj)
    (Relation.V.mono stepTy order'' (Relation.V.mono stepTy order' steppedHeld))
    (Relation.V.mono result order'' startedHeld) list given listHeld

end Values

/-! ### Each constructor -/

/-- A phrase and a cache translation, related at every state. -/
def Related {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) (safe : Meaning.Safe phrase Measure.Set.univ)
    (cached : Hom (Cache.CEnv context) (Cache (Cache.CV (Fragment.resultOf judgment)))) : Prop :=
  ∀ (state : World.St)
    (env : Hom (World.Omega state.world) (Meaning.Space.Types.environment context))
    (image : (Cache.CEnv context).Carrier),
    Rules.EnvRel context state env image →
      Relation.Comp (Relation.V (Fragment.resultOf judgment)) state
        (Hom.comp (Fragment.lawOf judgment)
          (Hom.comp (Meaning.Safe.Meaning.meaning phrase safe) env))
        (cached image)

section Constructors

variable {context : Syntax.Core.Ctx}

theorem Related.var {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var context ty)
    (safe : Meaning.Safe (Syntax.Core.Phrase.var boundVar) Measure.Set.univ) :
    Related (Syntax.Core.Phrase.var boundVar) safe (Cache.cunit (Cache.clookup boundVar)) :=
  fun _state env image held =>
    Relation.Comp.congr
      (Relation.Comp.cunit (related := Relation.V ty)
        (value := Hom.comp (Meaning.Space.Types.lookup boundVar) env) (Cache.clookup boundVar) image
        (Rules.EnvRel.lookup boundVar held))
      fun point =>
        congrArg (SFinite.pure (Meaning.Space.Types.space ty))
          (Meaning.Safe.Values.var_apply boundVar safe (env point)).symm

theorem Related.pureVal {data : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (select : Syntax.Binding.Renaming data context) (dataVars : Fragment.AllData data)
    (result : Cache.Data ty) (value : Syntax.Core.Phrase data (.val ty))
    (valueSafe : Meaning.Safe value Measure.Set.univ)
    (safe : Meaning.Safe (value.rename select) Measure.Set.univ) :
    Related (value.rename select) safe
      (Cache.cunit (Hom.comp (Cache.ofSpace result)
        (Hom.comp (Meaning.Safe.Meaning.meaning value valueSafe)
          (Fragment.dataEnv select dataVars)))) :=
  fun _state env image held =>
    Relation.Comp.cunit (related := Relation.V ty)
      (value := Hom.comp (Meaning.Safe.Meaning.meaning (value.rename select) safe) env)
      (Hom.comp (Cache.ofSpace result)
        (Hom.comp (Meaning.Safe.Meaning.meaning value valueSafe)
          (Fragment.dataEnv select dataVars)))
      image
      (Relation.V.of_data ty result fun point =>
        (Rules.rename_fixed select dataVars value valueSafe safe held point).trans
          (Cache.toSpace_ofSpace result _).symm)

theorem Related.pureCode {data : Syntax.Core.Ctx} {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    (select : Syntax.Binding.Renaming data context) (dataVars : Fragment.AllData data)
    (result : Cache.Data ty) (code : Syntax.Core.Phrase data (.code grade ty))
    (codeSafe : Meaning.Safe code Measure.Set.univ)
    (safe : Meaning.Safe (code.rename select) Measure.Set.univ) :
    Related (code.rename select) safe
      (Fragment.sampleCache result
        (Hom.comp (Meaning.Safe.Meaning.meaning code codeSafe)
          (Fragment.dataEnv select dataVars))) :=
  fun state env image held =>
    Relation.Comp.sample ty result state
      (Hom.comp (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty))
        (Hom.comp (Meaning.Safe.Meaning.meaning (code.rename select) safe) env))
      (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty)
        (Meaning.Safe.Meaning.meaning code codeSafe (Fragment.dataEnv select dataVars image)))
      (Fragment.sampleCache result
        (Hom.comp (Meaning.Safe.Meaning.meaning code codeSafe) (Fragment.dataEnv select dataVars))
        image)
      (fun point =>
        congrArg (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty))
          (Rules.rename_fixed select dataVars code codeSafe safe held point))
      (sampleCache_apply result
        (Hom.comp (Meaning.Safe.Meaning.meaning code codeSafe) (Fragment.dataEnv select dataVars))
        image state.heap)

theorem Related.pair {left right : Syntax.Type.Ty} {first : Syntax.Core.Phrase context (.val left)}
    {second : Syntax.Core.Phrase context (.val right)}
    {firstSafe : Meaning.Safe first Measure.Set.univ}
    {secondSafe : Meaning.Safe second Measure.Set.univ}
    {firstCache : Hom (Cache.CEnv context) (Cache (Cache.CV left))}
    {secondCache : Hom (Cache.CEnv context) (Cache (Cache.CV right))}
    (firstHeld : Related first firstSafe firstCache)
    (secondHeld : Related second secondSafe secondCache)
    (safe : Meaning.Safe (Syntax.Core.Phrase.pair first second) Measure.Set.univ) :
    Related (Syntax.Core.Phrase.pair first second) safe
      (Cache.cbind firstCache (Fragment.pairNext secondCache)) :=
  fun state env image held =>
    Relation.Comp.congr
      (pair_rule firstCache secondCache image state
        (Hom.comp (Meaning.Safe.Meaning.meaning first firstSafe) env)
        (Hom.comp (Meaning.Safe.Meaning.meaning second secondSafe) env)
        (firstHeld state env image held) fun later order =>
          secondHeld later (Hom.comp env order.extension.proj) image
            (Rules.EnvRel.mono context order held))
      fun point =>
        congrArg (SFinite.pure (Meaning.Space.Types.space (.product left right)))
          (Meaning.Safe.Rules.pair_apply first second safe firstSafe secondSafe (env point)).symm

theorem Related.projectFirst {left right : Syntax.Type.Ty}
    {child : Syntax.Core.Phrase context (.val (.product left right))}
    {childSafe : Meaning.Safe child Measure.Set.univ}
    {childCache : Hom (Cache.CEnv context) (Cache (Cache.CV (.product left right)))}
    (childHeld : Related child childSafe childCache)
    (safe : Meaning.Safe (Syntax.Core.Phrase.projectFirst child) Measure.Set.univ) :
    Related (Syntax.Core.Phrase.projectFirst child) safe
      (Cache.cbind childCache (Cache.cunit (Fragment.takeFirst (Cache.CEnv context) left right))) :=
  fun state env image held =>
    Relation.Comp.congr
      (projectFirst_rule childCache image state
        (Hom.comp (Meaning.Safe.Meaning.meaning child childSafe) env)
        (childHeld state env image held))
      fun point =>
        congrArg (SFinite.pure (Meaning.Space.Types.space left))
          (Meaning.Safe.Rules.projectFirst_apply child safe childSafe (env point)).symm

theorem Related.projectSecond {left right : Syntax.Type.Ty}
    {child : Syntax.Core.Phrase context (.val (.product left right))}
    {childSafe : Meaning.Safe child Measure.Set.univ}
    {childCache : Hom (Cache.CEnv context) (Cache (Cache.CV (.product left right)))}
    (childHeld : Related child childSafe childCache)
    (safe : Meaning.Safe (Syntax.Core.Phrase.projectSecond child) Measure.Set.univ) :
    Related (Syntax.Core.Phrase.projectSecond child) safe
      (Cache.cbind childCache
        (Cache.cunit (Fragment.takeSecond (Cache.CEnv context) left right))) :=
  fun state env image held =>
    Relation.Comp.congr
      (projectSecond_rule childCache image state
        (Hom.comp (Meaning.Safe.Meaning.meaning child childSafe) env)
        (childHeld state env image held))
      fun point =>
        congrArg (SFinite.pure (Meaning.Space.Types.space right))
          (Meaning.Safe.Rules.projectSecond_apply child safe childSafe (env point)).symm

theorem Related.lam {argument result : Syntax.Type.Ty}
    {body : Syntax.Core.Phrase (argument :: context) (.val result)}
    {bodySafe : Meaning.Safe body Measure.Set.univ}
    {bodyCache : Hom (Cache.CEnv (argument :: context)) (Cache (Cache.CV result))}
    (bodyHeld : Related body bodySafe bodyCache)
    (safe : Meaning.Safe (Syntax.Core.Phrase.lam body) Measure.Set.univ) :
    Related (Syntax.Core.Phrase.lam body) safe
      (Cache.cunit
        (Space.curry (Hom.comp bodyCache (Space.swap (Cache.CEnv context) (Cache.CV argument))))) :=
  fun state env image held =>
    lam_rule bodyCache image state
      (Hom.comp (Meaning.Safe.Meaning.meaning (Syntax.Core.Phrase.lam body) safe) env)
      fun later order input given inputHeld =>
        Relation.Comp.congr
          (bodyHeld later (Space.pair input (Hom.comp env order.extension.proj)) (given, image)
            ⟨inputHeld, Rules.EnvRel.mono context order held⟩)
          fun point =>
            congrArg (SFinite.pure (Meaning.Space.Types.space result))
              (Meaning.Safe.Values.lam_apply body safe bodySafe (env (order.extension.proj point))
                (input point)).symm

theorem Related.app {argument result : Syntax.Type.Ty}
    {function : Syntax.Core.Phrase context (.val (.arrow argument result))}
    {input : Syntax.Core.Phrase context (.val argument)}
    {functionSafe : Meaning.Safe function Measure.Set.univ}
    {inputSafe : Meaning.Safe input Measure.Set.univ}
    {functionCache : Hom (Cache.CEnv context) (Cache (Cache.CV (.arrow argument result)))}
    {inputCache : Hom (Cache.CEnv context) (Cache (Cache.CV argument))}
    (functionHeld : Related function functionSafe functionCache)
    (inputHeld : Related input inputSafe inputCache)
    (safe : Meaning.Safe (Syntax.Core.Phrase.app function input) Measure.Set.univ) :
    Related (Syntax.Core.Phrase.app function input) safe
      (Cache.cbind functionCache (Fragment.callNext inputCache)) :=
  fun state env image held =>
    Relation.Comp.congr
      (app_rule functionCache inputCache image state
        (Hom.comp (Meaning.Safe.Meaning.meaning function functionSafe) env)
        (Hom.comp (Meaning.Safe.Meaning.meaning input inputSafe) env)
        (functionHeld state env image held) fun later order =>
          inputHeld later (Hom.comp env order.extension.proj) image
            (Rules.EnvRel.mono context order held))
      fun point =>
        congrArg (SFinite.pure (Meaning.Space.Types.space result))
          (Meaning.Safe.Values.app_apply function input safe functionSafe inputSafe
            (env point)).symm

theorem Related.ite {ty : Syntax.Type.Ty} {condition : Syntax.Core.Phrase context (.val .bool)}
    {first second : Syntax.Core.Phrase context (.val ty)}
    {conditionSafe : Meaning.Safe condition Measure.Set.univ}
    {firstSafe : Meaning.Safe first Measure.Set.univ}
    {secondSafe : Meaning.Safe second Measure.Set.univ}
    {conditionCache : Hom (Cache.CEnv context) (Cache (Cache.CV .bool))}
    {firstCache secondCache : Hom (Cache.CEnv context) (Cache (Cache.CV ty))}
    (conditionHeld : Related condition conditionSafe conditionCache)
    (firstHeld : Related first firstSafe firstCache)
    (secondHeld : Related second secondSafe secondCache)
    (safe : Meaning.Safe (Syntax.Core.Phrase.ite condition first second) Measure.Set.univ) :
    Related (Syntax.Core.Phrase.ite condition first second) safe
      (Cache.cbind conditionCache (Fragment.choiceNext firstCache secondCache)) :=
  fun state env image held =>
    Relation.Comp.congr
      (ite_rule conditionCache firstCache secondCache image state
        (Hom.comp (Meaning.Safe.Meaning.meaning condition conditionSafe) env)
        (Hom.comp (Meaning.Safe.Meaning.meaning first firstSafe) env)
        (Hom.comp (Meaning.Safe.Meaning.meaning second secondSafe) env)
        (conditionHeld state env image held)
        (fun later order =>
          firstHeld later (Hom.comp env order.extension.proj) image
            (Rules.EnvRel.mono context order held))
        (fun later order =>
          secondHeld later (Hom.comp env order.extension.proj) image
            (Rules.EnvRel.mono context order held)))
      fun point =>
        congrArg (SFinite.pure (Meaning.Space.Types.space ty))
          ((branch_cond _ _ _ point).trans (Meaning.Safe.Values.ite_apply condition first second
            safe conditionSafe firstSafe secondSafe (env point)).symm)

theorem Related.listFold {element result : Syntax.Type.Ty} (elementData : Cache.Data element)
    {step : Syntax.Core.Phrase context (.val (.arrow element (.arrow result result)))}
    {initial : Syntax.Core.Phrase context (.val result)}
    {values : Syntax.Core.Phrase context (.val (.list element))}
    {stepSafe : Meaning.Safe step Measure.Set.univ}
    {initialSafe : Meaning.Safe initial Measure.Set.univ}
    {valuesSafe : Meaning.Safe values Measure.Set.univ}
    {stepCache : Hom (Cache.CEnv context)
      (Cache (Cache.CV (.arrow element (.arrow result result))))}
    {initialCache : Hom (Cache.CEnv context) (Cache (Cache.CV result))}
    {valuesCache : Hom (Cache.CEnv context) (Cache (Cache.CV (.list element)))}
    (stepHeld : Related step stepSafe stepCache)
    (initialHeld : Related initial initialSafe initialCache)
    (valuesHeld : Related values valuesSafe valuesCache)
    (safe : Meaning.Safe (Syntax.Core.Phrase.listFold step initial values) Measure.Set.univ) :
    Related (Syntax.Core.Phrase.listFold step initial values) safe
      (Cache.cbind stepCache (Fragment.foldAfterStep elementData initialCache valuesCache)) :=
  fun state env image held =>
    Relation.Comp.congr
      (fold_rule elementData stepCache initialCache valuesCache image state
        (Hom.comp (Meaning.Safe.Meaning.meaning step stepSafe) env)
        (Hom.comp (Meaning.Safe.Meaning.meaning initial initialSafe) env)
        (Hom.comp (Meaning.Safe.Meaning.meaning values valuesSafe) env)
        (stepHeld state env image held)
        (fun later order =>
          initialHeld later (Hom.comp env order.extension.proj) image
            (Rules.EnvRel.mono context order held))
        (fun _later order after order' =>
          valuesHeld after (Hom.comp (Hom.comp env order.extension.proj) order'.extension.proj)
            image (Rules.EnvRel.mono context order' (Rules.EnvRel.mono context order held))))
      fun point =>
        congrArg (SFinite.pure (Meaning.Space.Types.space result))
          ((foldValue_apply _ _ _ point).trans (Meaning.Safe.Values.listFold_apply step initial
            values safe stepSafe initialSafe valuesSafe (env point)).symm)

theorem Related.thunk {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    {body : Syntax.Core.Phrase context (.code grade result)}
    {bodySafe : Meaning.Safe body Measure.Set.univ}
    {bodyCache : Hom (Cache.CEnv context) (Cache (Cache.CV result))}
    (bodyHeld : Related body bodySafe bodyCache)
    (safe : Meaning.Safe (Syntax.Core.Phrase.thunk body) Measure.Set.univ) :
    Related (Syntax.Core.Phrase.thunk body) safe (Cache.cunit bodyCache) :=
  fun state env image held =>
    thunk_rule bodyCache image state
      (Hom.comp (Meaning.Safe.Meaning.meaning (Syntax.Core.Phrase.thunk body) safe) env)
      fun later order =>
        Relation.Comp.congr
          (bodyHeld later (Hom.comp env order.extension.proj) image
            (Rules.EnvRel.mono context order held))
          fun point =>
            congrArg (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space result))
              (Meaning.Safe.Values.thunk_apply body safe bodySafe
                (env (order.extension.proj point))).symm

theorem Related.force {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    {child : Syntax.Core.Phrase context (.val (.thunk grade result))}
    {childSafe : Meaning.Safe child Measure.Set.univ}
    {childCache : Hom (Cache.CEnv context) (Cache (Cache.CV (.thunk grade result)))}
    (childHeld : Related child childSafe childCache)
    (safe : Meaning.Safe (Syntax.Core.Phrase.force child) Measure.Set.univ) :
    Related (Syntax.Core.Phrase.force child) safe
      (Cache.cbind childCache
        (Space.second (Cache.CEnv context) (Cache.CV (.thunk grade result)))) :=
  fun state env image held =>
    Relation.Comp.congr
      (force_rule childCache image state
        (Hom.comp (Meaning.Safe.Meaning.meaning child childSafe) env)
        (childHeld state env image held))
      fun point =>
        congrArg (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space result))
          (Meaning.Safe.Values.force_apply child safe childSafe (env point)).symm

theorem Related.ret {result : Syntax.Type.Ty} {value : Syntax.Core.Phrase context (.val result)}
    {valueSafe : Meaning.Safe value Measure.Set.univ}
    {valueCache : Hom (Cache.CEnv context) (Cache (Cache.CV result))}
    (valueHeld : Related value valueSafe valueCache)
    (safe : Meaning.Safe (Syntax.Core.Phrase.ret value) Measure.Set.univ) :
    Related (Syntax.Core.Phrase.ret value) safe valueCache :=
  fun state env image held =>
    Relation.Comp.congr (valueHeld state env image held) fun point =>
      Eq.trans
        (SFinite.ofProbability_pure (Meaning.Safe.Meaning.meaning value valueSafe (env point))).symm
        (congrArg (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space result))
          (Meaning.Safe.Rules.ret_everywhere_of value safe valueSafe (env point)).symm)

theorem Related.lift {result : Syntax.Type.Ty}
    {body : Syntax.Core.Phrase context (.code .prob result)}
    {bodySafe : Meaning.Safe body Measure.Set.univ}
    {bodyCache : Hom (Cache.CEnv context) (Cache (Cache.CV result))}
    (bodyHeld : Related body bodySafe bodyCache)
    (safe : Meaning.Safe (Syntax.Core.Phrase.lift body) Measure.Set.univ) :
    Related (Syntax.Core.Phrase.lift body) safe bodyCache :=
  fun state env image held =>
    Relation.Comp.congr (bodyHeld state env image held) fun point =>
      (Rules.lift_everywhere body safe bodySafe (env point)).symm

theorem Related.bind {left right : Syntax.Type.Grade} {first result : Syntax.Type.Ty}
    {source : Syntax.Core.Phrase context (.code left first)}
    {body : Syntax.Core.Phrase (first :: context) (.code right result)}
    {sourceSafe : Meaning.Safe source Measure.Set.univ}
    {bodySafe : Meaning.Safe body Measure.Set.univ}
    {sourceCache : Hom (Cache.CEnv context) (Cache (Cache.CV first))}
    {bodyCache : Hom (Cache.CEnv (first :: context)) (Cache (Cache.CV result))}
    (sourceHeld : Related source sourceSafe sourceCache)
    (bodyHeld : Related body bodySafe bodyCache)
    (safe : Meaning.Safe (Syntax.Core.Phrase.bind source body) Measure.Set.univ) :
    Related (Syntax.Core.Phrase.bind source body) safe
      (Cache.cbind sourceCache
        (Hom.comp bodyCache (Space.swap (Cache.CEnv context) (Cache.CV first)))) :=
  fun state env image held =>
    Relation.Comp.congr
      (Relation.Comp.cbind (related := Relation.V first) (further := Relation.V result) sourceCache
        (Hom.comp bodyCache (Space.swap (Cache.CEnv context) (Cache.CV first))) image
        (sourceHeld state env image held)
        (Hom.comp (Meaning.Space.Monad.Laws.embed right (Meaning.Space.Types.space result))
          (Hom.comp (Meaning.Safe.Meaning.meaning body bodySafe)
            (Space.pair (Space.second (World.Omega state.world) (Meaning.Space.Types.space first))
              (Hom.comp env
                (Space.first (World.Omega state.world) (Meaning.Space.Types.space first))))))
        fun later order value given valueHeld =>
          bodyHeld later (Space.pair value (Hom.comp env order.extension.proj)) (given, image)
            ⟨valueHeld, Rules.EnvRel.mono context order held⟩)
      fun point =>
        (SFinite.bindContext_apply _ _ point).trans (Eq.trans
          (congrArg (SFinite.bind _) (Hom.ext fun _ => rfl))
          (Meaning.Safe.Meaning.bind_embed_everywhere source body safe sourceSafe bodySafe
            (env point)).symm)

theorem Related.score {weight : Syntax.Core.Phrase context (.val (.real .nonneg))}
    {weightSafe : Meaning.Safe weight Measure.Set.univ}
    {weightCache : Hom (Cache.CEnv context) (Cache (Cache.CV (.real .nonneg)))}
    (weightHeld : Related weight weightSafe weightCache)
    (safe : Meaning.Safe (Syntax.Core.Phrase.score weight) Measure.Set.univ) :
    Related (Syntax.Core.Phrase.score weight) safe
      (Cache.cbind weightCache
        (Hom.comp Fragment.scoreCache
          (Space.second (Cache.CEnv context) (Cache.CV (.real .nonneg))))) :=
  fun state env image held =>
    Relation.Comp.congr
      (score_rule weightCache image state
        (Hom.comp (Meaning.Safe.Meaning.meaning weight weightSafe) env)
        (weightHeld state env image held))
      fun point => (Meaning.Safe.Rules.score_apply weight safe weightSafe (env point)).symm

end Constructors

/-- **The fundamental lemma.** Every phrase of the fragment is related to its
translation, by its own constructor's rule. -/
theorem _root_.RePPL.Ch.MemScope.Fragment.Frag.related :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      {phrase : Syntax.Core.Phrase context judgment} →
      (fragment : Fragment.Frag phrase) →
      (safe : Meaning.Safe phrase Measure.Set.univ) →
      Related phrase safe fragment.translate
  | _, _, _, .var boundVar, safe => Related.var boundVar safe
  | _, _, _, .pureVal select dataVars result value valueSafe, safe =>
      Related.pureVal select dataVars result value valueSafe safe
  | _, _, _, .pureCode select dataVars result code codeSafe, safe =>
      Related.pureCode select dataVars result code codeSafe safe
  | _, _, _, .pair first second, safe =>
      Related.pair (first.related first.safe) (second.related second.safe) safe
  | _, _, _, .projectFirst child, safe => Related.projectFirst (child.related child.safe) safe
  | _, _, _, .projectSecond child, safe => Related.projectSecond (child.related child.safe) safe
  | _, _, _, .lam body, safe => Related.lam (body.related body.safe) safe
  | _, _, _, .app function input, safe =>
      Related.app (function.related function.safe) (input.related input.safe) safe
  | _, _, _, .ite condition first second, safe =>
      Related.ite (condition.related condition.safe) (first.related first.safe)
        (second.related second.safe) safe
  | _, _, _, .listFold elementData step initial values, safe =>
      Related.listFold elementData (step.related step.safe) (initial.related initial.safe)
        (values.related values.safe) safe
  | _, _, _, .thunk body, safe => Related.thunk (body.related body.safe) safe
  | _, _, _, .force child, safe => Related.force (child.related child.safe) safe
  | _, _, _, .ret value, safe => Related.ret (value.related value.safe) safe
  | _, _, _, .lift body, safe => Related.lift (body.related body.safe) safe
  | _, _, _, .bind source body, safe =>
      Related.bind (source.related source.safe) (body.related body.safe) safe
  | _, _, _, .score weight, safe => Related.score (weight.related weight.safe) safe
  | _, _, _, .mem select dataVars keyEvidence resultEvidence resultData body bodySafe, safe =>
      Rules.mem_related select dataVars keyEvidence resultEvidence resultData body bodySafe safe

/-! ### The observation -/

/-- A data context's environment, in the cache. -/
noncomputable def envImage :
    {context : Syntax.Core.Ctx} →
      Fragment.AllData context →
      (Meaning.Space.Types.environment context).Carrier →
      (Cache.CEnv context).Carrier
  | [], _, _ => PUnit.unit
  | _ :: _, data, env => (Cache.ofSpace data.1 env.1, envImage data.2 env.2)

theorem envImage_related :
    {context : Syntax.Core.Ctx} →
      (data : Fragment.AllData context) →
      (env : (Meaning.Space.Types.environment context).Carrier) →
      (state : World.St) →
      Rules.EnvRel context state (Hom.constant _ _ env) (envImage data env)
  | [], _, _, _ => trivial
  | ty :: _, data, env, state =>
      ⟨Relation.V.constant ty data.1 state env.1, envImage_related data.2 env.2 state⟩

/-- The first state: no tables, an empty heap. -/
noncomputable def _root_.RePPL.Ch.MemScope.World.St.initial : World.St where
  world := []
  heap := Cache.emptyHeap
  fresh := rfl
  clean := fun _ _ => rfl

/-- **The cache theorem.** A program of the fragment over a data context, at a data
result: the cache's law with its heap hidden is the source's law. -/
theorem cache_sound {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    {phrase : Syntax.Core.Phrase context judgment} (fragment : Fragment.Frag phrase)
    (contextData : Fragment.AllData context) (result : Cache.Data (Fragment.resultOf judgment))
    (env : (Meaning.Space.Types.environment context).Carrier) :
    SFinite.map
        (Hom.comp (Cache.toSpace result)
          (Space.first (Cache.CV (Fragment.resultOf judgment)) Cache.Heap))
        (fragment.translate (envImage contextData env) Cache.emptyHeap) =
      Fragment.lawOf judgment (Meaning.Safe.Meaning.meaning phrase fragment.safe env) := by
  let state := World.St.initial
  let source : Hom (World.Omega state.world)
      (SFinite.object (Meaning.Space.Types.space (Fragment.resultOf judgment))) :=
    Hom.comp (Fragment.lawOf judgment)
      (Hom.comp (Meaning.Safe.Meaning.meaning phrase fragment.safe) (Hom.constant _ _ env))
  let kernel : Hom
      (Space.product (World.Omega state.world)
        (Meaning.Space.Types.space (Fragment.resultOf judgment)))
      (SFinite.object (Meaning.Space.Types.space (Fragment.resultOf judgment))) :=
    Hom.comp (SFinite.unit (Meaning.Space.Types.space (Fragment.resultOf judgment)))
      (Space.second (World.Omega state.world)
        (Meaning.Space.Types.space (Fragment.resultOf judgment)))
  let observer : Hom (Space.product (Cache.CV (Fragment.resultOf judgment)) Cache.Heap)
      (SFinite.object (Meaning.Space.Types.space (Fragment.resultOf judgment))) :=
    Hom.comp (SFinite.unit (Meaning.Space.Types.space (Fragment.resultOf judgment)))
      (Hom.comp (Cache.toSpace result)
        (Space.first (Cache.CV (Fragment.resultOf judgment)) Cache.Heap))
  have held := fragment.related fragment.safe state (Hom.constant _ _ env)
    (envImage contextData env) (envImage_related contextData env state)
    (Meaning.Space.Types.space (Fragment.resultOf judgment)) kernel observer
    (fun later order value image valueHeld =>
      Eq.symm (Eq.trans
        (World.run_congr later (first := Hom.comp kernel (Space.pair order.extension.proj value))
          (second := Hom.constant _ _ (observer (image, later.heap))) fun point =>
            congrArg (SFinite.pure (Meaning.Space.Types.space (Fragment.resultOf judgment)))
              (Relation.V.to_data _ result valueHeld point))
        (World.run_constant later _)))
  refine Eq.trans held.symm ?_
  refine (SFinite.pure_bind _ _).trans ?_
  refine (SFinite.bindContext_apply source kernel _).trans ?_
  refine Eq.trans ?_
    (SFinite.bind_unit
      (Fragment.lawOf judgment (Meaning.Safe.Meaning.meaning phrase fragment.safe env)))
  exact congrArg (SFinite.bind _) (Hom.ext fun _ => rfl)

end RePPL.Ch.MemScope.Sound
