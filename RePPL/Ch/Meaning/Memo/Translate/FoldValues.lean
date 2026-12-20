module

public import RePPL.Ch.Meaning.Memo.Translate.Coercion
public import RePPL.Ch.Syntax.Type.Effect.Layer
public import RePPL.Ch.Meaning.Space.Data

@[expose] public section

set_option autoImplicit false

/-!
# A fold's values, related through store passing

A fold whose algebra's arrows do not read is related to the fold of the
translated algebra over the same tree, at each sort's result latent
(`V.fold`). Its results may themselves read: a result can be a function that
reads, so a fold that builds such functions is related to the fold that builds
their translations. The proof is by induction on the tree. At a node, the
layer of folded children is related to the translated layer (`V.layerFields`):
its field carries no effect, and each child is related by induction. The
algebra's arrow at the node's sort then relates the two applications
(`V.algebraAt`).

The relation `V` names the type a translated value has. Here that type is the
target's own, a layer over the translated results, which store passing reaches
only up to an equation (`Fields.passing_layerLatent`, `Latents.passing_getD`).
So each lemma takes its own equation, and the decompositions through sums,
products and arrows (`V.sum_inl`, `V.sum_inr`, `V.pair`,
`V.pureArrow_apply`) hold at any.
-/

namespace RePPL.Ch.Meaning.Memo.Translate

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type

variable {carried : Carried} (realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store))

namespace V

theorem sum_inl {left right left' right' : Ty} {first : Latent Effect left} {second : Latent Effect right}
    (mapped : Latent.passing carried.store (ty := .sum left right) (first, second) = .sum left' right')
    (firstMap : Latent.passing carried.store first = left')
    (source : Hom (Sound.TableSpace carried) (Space.Types.space (.sum left right)))
    (value : (Space.Types.space left').Carrier) (store : (Sound.StoreSpace carried.store).Carrier) :
    @V carried realize world (.sum left right) (.sum left' right') (first, second) mapped source (Sum.inl value) store ↔
      ∃ family, source = Hom.comp (Space.inl _ _) family ∧ V carried realize world first firstMap family value store := by
  have secondMap : Latent.passing carried.store second = right' :=
    (Ty.sum.inj (show Ty.sum (Latent.passing carried.store first) (Latent.passing carried.store second) =
      .sum left' right' from mapped)).2
  cases firstMap
  cases secondMap
  exact Iff.rfl

theorem sum_inr {left right left' right' : Ty} {first : Latent Effect left} {second : Latent Effect right}
    (mapped : Latent.passing carried.store (ty := .sum left right) (first, second) = .sum left' right')
    (secondMap : Latent.passing carried.store second = right')
    (source : Hom (Sound.TableSpace carried) (Space.Types.space (.sum left right)))
    (value : (Space.Types.space right').Carrier) (store : (Sound.StoreSpace carried.store).Carrier) :
    @V carried realize world (.sum left right) (.sum left' right') (first, second) mapped source (Sum.inr value) store ↔
      ∃ family, source = Hom.comp (Space.inr _ _) family ∧ V carried realize world second secondMap family value store := by
  have firstMap : Latent.passing carried.store first = left' :=
    (Ty.sum.inj (show Ty.sum (Latent.passing carried.store first) (Latent.passing carried.store second) =
      .sum left' right' from mapped)).1
  cases firstMap
  cases secondMap
  exact Iff.rfl

theorem pair {left right left' right' : Ty} {first : Latent Effect left} {second : Latent Effect right}
    (mapped : Latent.passing carried.store (ty := .product left right) (first, second) = .product left' right')
    (firstMap : Latent.passing carried.store first = left')
    (secondMap : Latent.passing carried.store second = right')
    (source : Hom (Sound.TableSpace carried) (Space.Types.space (.product left right)))
    (value : (Space.Types.space (.product left' right')).Carrier) (store : (Sound.StoreSpace carried.store).Carrier) :
    V carried realize world (first, second) mapped source value store ↔
      V carried realize world first firstMap (Hom.comp (Space.first _ _) source) value.1 store ∧
        V carried realize world second secondMap (Hom.comp (Space.second _ _) source) value.2 store := by
  cases firstMap
  cases secondMap
  exact Iff.rfl

theorem pureArrow_apply {argument answer argument' answer' : Ty}
    {given : Latent Effect argument} {returned : Latent Effect answer}
    (mapped : Latent.passing carried.store (ty := .arrow argument answer) (.pure, given, returned) =
      .arrow argument' answer')
    (givenMap : Latent.passing carried.store given = argument')
    (returnedMap : Latent.passing carried.store returned = answer')
    (source : Hom (Sound.TableSpace carried) (Space.Types.space (.arrow argument answer)))
    (function : (Space.Types.space (.arrow argument' answer')).Carrier)
    (store : (Sound.StoreSpace carried.store).Carrier)
    (related : V carried realize world (.pure, given, returned) mapped source function store)
    (later : (Sound.StoreSpace carried.store).Carrier) (above : world.le store later)
    (family : Hom (Sound.TableSpace carried) (Space.Types.space argument))
    (value : (Space.Types.space argument').Carrier)
    (holds : V carried realize world given givenMap family value later) :
    V carried realize world returned returnedMap (Values.applyFamily source family)
      ((show Hom (Space.Types.space argument') (Space.Types.space answer') from function) value) later := by
  cases givenMap
  cases returnedMap
  exact (Coercion.values_pureArrow_iff realize world given returned source function store).mp related
    later above family value holds

end V

section Layer

variable (child child' : Nat → Ty) (childLatent : (sort : Nat) → Latent Effect (child sort))
  (childMap : ∀ sort, Latent.passing carried.store (childLatent sort) = child' sort)

include childMap

theorem passing_childrenLatent' (head : Nat) (rest : List Nat) :
    Latent.passing carried.store (Ty.childrenLatent child childLatent head rest) = Ty.children child' head rest :=
  (Ty.passing_childrenLatent child childLatent carried.store head rest).trans
    (congrArg (fun child => Ty.children child head rest) (funext childMap))

theorem passing_partLatent' (kids : List Nat) (field : Ty) :
    Latent.passing carried.store (Ty.partLatent child childLatent kids field) = Ty.part child' kids field :=
  (Ty.passing_partLatent child childLatent carried.store kids field).trans
    (congrArg (fun child => Ty.part child kids field) (funext childMap))

theorem passing_layerLatent' {ctors : List (List Nat)} (list : FieldList ctors) :
    Latent.passing carried.store (FieldList.layerLatent child childLatent list) =
      Ty.sumOf (list.parts child') :=
  (FieldList.passing_layerLatent child childLatent carried.store list).trans
    (congrArg (fun child => Ty.sumOf (list.parts child)) (funext childMap))

theorem V.children (store : (Sound.StoreSpace carried.store).Carrier) :
    (head : Nat) → (rest : List Nat) →
      (subs : (index : Fin (head :: rest).length) →
        Hom (Sound.TableSpace carried) (Space.Data.Ty.childSpaces child (head :: rest) index)) →
      (subs' : (index : Fin (head :: rest).length) →
        (Space.Data.Ty.childSpaces child' (head :: rest) index).Carrier) →
      (∀ index, V carried realize world (childLatent ((head :: rest).get index)) (childMap _) (subs index)
        (subs' index) store) →
      V carried realize world (Ty.childrenLatent child childLatent head rest)
        (passing_childrenLatent' child child' childLatent childMap head rest)
        (Hom.comp (Space.Data.Ty.childrenOfHom child head rest) (Space.tuple subs))
        (Space.Data.Ty.childrenOfHom child' head rest subs') store
  | head, [], subs, subs', holds => by
      have same : Hom.comp (Space.Data.Ty.childrenOfHom child head []) (Space.tuple subs) =
          subs ⟨0, Nat.succ_pos _⟩ := Hom.ext fun _ => rfl
      rw [same]
      exact holds ⟨0, Nat.succ_pos _⟩
  | head, next :: rest, subs, subs', holds => by
      refine (V.pair realize world _ (childMap head)
        (passing_childrenLatent' child child' childLatent childMap next rest) _ _ store).mpr ⟨?_, ?_⟩
      · have same : Hom.comp (Space.first _ _)
            (Hom.comp (Space.Data.Ty.childrenOfHom child head (next :: rest)) (Space.tuple subs)) =
            subs ⟨0, Nat.succ_pos _⟩ := Hom.ext fun _ => rfl
        rw [same]
        exact holds ⟨0, Nat.succ_pos _⟩
      · have same : Hom.comp (Space.second _ _)
            (Hom.comp (Space.Data.Ty.childrenOfHom child head (next :: rest)) (Space.tuple subs)) =
            Hom.comp (Space.Data.Ty.childrenOfHom child next rest)
              (Space.tuple fun index => subs ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩) :=
          Hom.ext fun _ => rfl
        rw [same]
        exact V.children store next rest (fun index => subs ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩)
          (fun index => subs' ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩)
          (fun index => holds ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩)

theorem V.part (store : (Sound.StoreSpace carried.store).Carrier) (field : Ty)
    (fieldValue : (Space.Types.space field).Carrier) :
    (kids : List Nat) →
      (subs : (index : Fin kids.length) →
        Hom (Sound.TableSpace carried) (Space.Data.Ty.childSpaces child kids index)) →
      (subs' : (index : Fin kids.length) → (Space.Data.Ty.childSpaces child' kids index).Carrier) →
      (∀ index, V carried realize world (childLatent (kids.get index)) (childMap _) (subs index) (subs' index) store) →
      V carried realize world (Ty.partLatent child childLatent kids field)
        (passing_partLatent' child child' childLatent childMap kids field)
        (Hom.comp (Space.Data.Ty.closePartHom child kids field)
          (Space.pair (Hom.constant _ _ fieldValue) (Space.tuple subs)))
        (Space.Data.Ty.closePartHom child' kids field (fieldValue, subs')) store
  | [], subs, subs', _ => by
      refine (V.pure realize world _ _ store).mpr (Hom.ext fun _ => rfl)
  | head :: rest, subs, subs', holds => by
      refine (V.pair realize world _ (Latent.passing_fill_pure carried.store field)
        (passing_childrenLatent' child child' childLatent childMap head rest) _ _ store).mpr ⟨?_, ?_⟩
      · exact (V.pure realize world _ _ store).mpr (Hom.ext fun _ => rfl)
      · have same : Hom.comp (Space.second _ _)
            (Hom.comp (Space.Data.Ty.closePartHom child (head :: rest) field)
              (Space.pair (Hom.constant _ _ fieldValue) (Space.tuple subs))) =
            Hom.comp (Space.Data.Ty.childrenOfHom child head rest) (Space.tuple subs) :=
          Hom.ext fun _ => rfl
        rw [same]
        exact V.children realize world child child' childLatent childMap store head rest subs subs' holds

theorem V.layer (store : (Sound.StoreSpace carried.store).Carrier) :
    {ctors : List (List Nat)} → (list : FieldList ctors) → (ctor : Fin ctors.length) →
      (fieldValue : (Space.Types.FieldList.fieldSpace list ctor.val).Carrier) →
      (subs : (index : Fin (ctors.get ctor).length) →
        Hom (Sound.TableSpace carried) (Space.Data.Ty.childSpaces child (ctors.get ctor) index)) →
      (subs' : (index : Fin (ctors.get ctor).length) →
        (Space.Data.Ty.childSpaces child' (ctors.get ctor) index).Carrier) →
      (∀ index, V carried realize world (childLatent ((ctors.get ctor).get index)) (childMap _) (subs index)
        (subs' index) store) →
      V carried realize world (FieldList.layerLatent child childLatent list)
        (passing_layerLatent' child child' childLatent childMap list)
        (Hom.comp (Space.Data.FieldList.closeLayerHom child list)
          (Hom.comp (Space.sigmaMk (Space.Data.FieldList.layerFamily child list) ctor)
            (Space.pair (Hom.constant _ _ fieldValue) (Space.tuple subs))))
        (Space.Data.FieldList.closeLayerHom child' list ⟨ctor, fieldValue, subs'⟩) store
  | _, .nil, ctor, _, _, _, _ => ctor.elim0
  | kids :: _, .cons field .nil, ⟨0, _⟩, fieldValue, subs, subs', holds => by
      have same : Hom.comp (Space.Data.FieldList.closeLayerHom child (.cons field .nil))
          (Hom.comp (Space.sigmaMk (Space.Data.FieldList.layerFamily child (.cons field .nil)) ⟨0, Nat.succ_pos _⟩)
            (Space.pair (Hom.constant _ _ fieldValue) (Space.tuple subs))) =
          Hom.comp (Space.Data.Ty.closePartHom child kids field)
            (Space.pair (Hom.constant _ _ fieldValue) (Space.tuple subs)) := Hom.ext fun _ => rfl
      rw [same]
      exact V.part realize world child child' childLatent childMap store field fieldValue kids subs subs' holds
  | _ :: _, .cons _ .nil, ⟨_ + 1, bound⟩, _, _, _, _ =>
      absurd (Nat.lt_of_succ_lt_succ bound) (Nat.not_lt_zero _)
  | kids :: _ :: _, .cons field (.cons next rest), ⟨0, _⟩, fieldValue, subs, subs', holds => by
      refine (V.sum_inl realize world _ (passing_partLatent' child child' childLatent childMap kids field) _ _
        store).mpr ⟨Hom.comp (Space.Data.Ty.closePartHom child kids field)
          (Space.pair (Hom.constant _ _ fieldValue) (Space.tuple subs)), Hom.ext fun _ => rfl, ?_⟩
      exact V.part realize world child child' childLatent childMap store field fieldValue kids subs subs' holds
  | _ :: _ :: _, .cons field (.cons next rest), ⟨ctor + 1, bound⟩, fieldValue, subs, subs', holds => by
      refine (V.sum_inr realize world _ (passing_layerLatent' child child' childLatent childMap (.cons next rest)) _ _
        store).mpr ⟨Hom.comp (Space.Data.FieldList.closeLayerHom child (.cons next rest))
          (Hom.comp (Space.sigmaMk (Space.Data.FieldList.layerFamily child (.cons next rest))
            ⟨ctor, Nat.lt_of_succ_lt_succ bound⟩)
            (Space.pair (Hom.constant _ _ fieldValue) (Space.tuple subs))), Hom.ext fun _ => rfl, ?_⟩
      exact V.layer store (.cons next rest) ⟨ctor, Nat.lt_of_succ_lt_succ bound⟩ fieldValue subs subs' holds

theorem passing_fieldsLayerLatent' {children : Children} (fields : Fields children) (sort : Nat) :
    Latent.passing carried.store (Fields.layerLatent child childLatent fields sort) =
      fields.layerOver child' sort :=
  passing_layerLatent' child child' childLatent childMap (fields.at sort)

theorem V.layerFields (store : (Sound.StoreSpace carried.store).Carrier) :
    {children : Children} → (fields : Fields children) → (sort : Nat) →
      (ctor : Fin (Children.ctors children sort).length) →
      (fieldValue : (Space.Types.Fields.fieldSpace fields sort ctor.val).Carrier) →
      (subs : (index : Fin ((Children.ctors children sort).get ctor).length) →
        Hom (Sound.TableSpace carried)
          (Space.Data.Ty.childSpaces child ((Children.ctors children sort).get ctor) index)) →
      (subs' : (index : Fin ((Children.ctors children sort).get ctor).length) →
        (Space.Data.Ty.childSpaces child' ((Children.ctors children sort).get ctor) index).Carrier) →
      (∀ index, V carried realize world (childLatent (((Children.ctors children sort).get ctor).get index))
        (childMap _) (subs index) (subs' index) store) →
      V carried realize world (Fields.layerLatent child childLatent fields sort)
        (passing_fieldsLayerLatent' child child' childLatent childMap fields sort)
        (Hom.comp (Space.Data.Fields.closeLayerHom child fields sort)
          (Hom.comp (Space.sigmaMk _ ctor) (Space.pair (Hom.constant _ _ fieldValue) (Space.tuple subs))))
        (Space.Data.Fields.closeLayerHom child' fields sort ⟨ctor, fieldValue, subs'⟩) store
  | _, .nil, _, ctor, _, _, _, _ => ctor.elim0
  | _, .cons head _, 0, ctor, fieldValue, subs, subs', holds =>
      V.layer realize world child child' childLatent childMap store head ctor fieldValue subs subs' holds
  | _, .cons _ tail, sort + 1, ctor, fieldValue, subs, subs', holds =>
      V.layerFields store tail sort ctor fieldValue subs subs' holds

theorem V.algebraAt :
    {children : Children} → (fields : Fields children) → (results results' : Nat → Ty) →
      (resultLatent : (sort : Nat) → Latent Effect (results sort)) →
      (resultMap : ∀ sort, Latent.passing carried.store (resultLatent sort) = results' sort) →
      (mapped : Latent.passing carried.store (Fields.algebraLatent child childLatent fields results resultLatent) =
        Fields.algebraOver child' fields results') →
      (algebra : Hom (Sound.TableSpace carried) (Space.Types.space (Fields.algebraOver child fields results))) →
      (algebra' : (Space.Types.space (Fields.algebraOver child' fields results')).Carrier) →
      (store : (Sound.StoreSpace carried.store).Carrier) →
      V carried realize world (Fields.algebraLatent child childLatent fields results resultLatent) mapped algebra
        algebra' store →
      (sort : Nat) → (later : (Sound.StoreSpace carried.store).Carrier) → world.le store later →
      (family : Hom (Sound.TableSpace carried) (Space.Types.space (fields.layerOver child sort))) →
      (value : (Space.Types.space (fields.layerOver child' sort)).Carrier) →
      V carried realize world (Fields.layerLatent child childLatent fields sort)
        (passing_fieldsLayerLatent' child child' childLatent childMap fields sort) family value later →
      V carried realize world (resultLatent sort) (resultMap sort)
        (Values.applyFamily (Hom.comp (Space.Data.Fields.algebraAtHom child fields results sort) algebra) family)
        (Space.Data.Fields.algebraAtHom child' fields results' sort algebra' value) later
  | _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, value, _ => value.1.elim0
  | _, .cons head .nil, _, _, resultLatent, resultMap, mapped, algebra, algebra', store, related, 0, later, above,
      family, value, holds =>
      V.pureArrow_apply realize world mapped (passing_layerLatent' child child' childLatent childMap head)
        (resultMap 0) algebra algebra' store related later above family value holds
  | _, .cons _ .nil, _, _, _, _, _, _, _, _, _, _ + 1, _, _, _, value, _ => value.1.elim0
  | _, .cons head (.cons next rest), results, results', resultLatent, resultMap, mapped, algebra, algebra', store,
      related, 0, later, above, family, value, holds => by
      have arrowMap : Latent.passing carried.store
          (ty := .arrow (Ty.sumOf (head.parts child)) (results 0))
          (.pure, FieldList.layerLatent child childLatent head, resultLatent 0) =
          .arrow (Ty.sumOf (head.parts child')) (results' 0) := by
        change Ty.arrow _ _ = _
        rw [passing_layerLatent' child child' childLatent childMap head, resultMap 0]
      have restMap : Latent.passing carried.store
          (Fields.algebraLatent child childLatent (.cons next rest) (fun sort => results (sort + 1))
            (fun sort => resultLatent (sort + 1))) =
          Fields.algebraOver child' (.cons next rest) (fun sort => results' (sort + 1)) := by
        rw [Fields.passing_algebraLatent child childLatent carried.store (.cons next rest)]
        have children : (fun sort => Latent.passing carried.store (childLatent sort)) = child' := funext childMap
        have answers : (fun sort => Latent.passing carried.store (resultLatent (sort + 1))) =
            fun sort => results' (sort + 1) := funext fun sort => resultMap (sort + 1)
        rw [children, answers]
      have parts := (V.pair realize world mapped arrowMap restMap algebra algebra' store).mp related
      exact V.pureArrow_apply realize world arrowMap (passing_layerLatent' child child' childLatent childMap head)
        (resultMap 0) _ algebra'.1 store parts.1 later above family value holds
  | _, .cons head (.cons next rest), results, results', resultLatent, resultMap, mapped, algebra, algebra', store,
      related, sort + 1, later, above, family, value, holds => by
      have arrowMap : Latent.passing carried.store
          (ty := .arrow (Ty.sumOf (head.parts child)) (results 0))
          (.pure, FieldList.layerLatent child childLatent head, resultLatent 0) =
          .arrow (Ty.sumOf (head.parts child')) (results' 0) := by
        change Ty.arrow _ _ = _
        rw [passing_layerLatent' child child' childLatent childMap head, resultMap 0]
      have restMap : Latent.passing carried.store
          (Fields.algebraLatent child childLatent (.cons next rest) (fun sort => results (sort + 1))
            (fun sort => resultLatent (sort + 1))) =
          Fields.algebraOver child' (.cons next rest) (fun sort => results' (sort + 1)) := by
        rw [Fields.passing_algebraLatent child childLatent carried.store (.cons next rest)]
        have children : (fun sort => Latent.passing carried.store (childLatent sort)) = child' := funext childMap
        have answers : (fun sort => Latent.passing carried.store (resultLatent (sort + 1))) =
            fun sort => results' (sort + 1) := funext fun sort => resultMap (sort + 1)
        rw [children, answers]
      have parts := (V.pair realize world mapped arrowMap restMap algebra algebra' store).mp related
      exact V.algebraAt (.cons next rest) (fun sort => results (sort + 1)) (fun sort => results' (sort + 1))
        (fun sort => resultLatent (sort + 1)) (fun sort => resultMap (sort + 1)) restMap _ algebra'.2 store
        parts.2 sort later above family value holds

end Layer

/-- **A fold of related algebras.** An algebra whose arrows do not read, related
to its translation, folds a tree to a result related to the translated
algebra's fold of the same tree, at each sort's result latent. -/
theorem V.fold {children : Children} (fields : Fields children) {results results' : List Ty}
    (latents : Latents results)
    (passes : ∀ sort, Latent.passing carried.store (latents.get sort) = results'.getD sort .unit)
    (mapped : Latent.passing carried.store (Ty.algebraLatent fields latents) = Ty.algebra fields results')
    (algebra : Hom (Sound.TableSpace carried) (Space.Types.space (Ty.algebra fields results)))
    (algebra' : (Space.Types.space (Ty.algebra fields results')).Carrier)
    (store : (Sound.StoreSpace carried.store).Carrier)
    (related : V carried realize world (Ty.algebraLatent fields latents) mapped algebra algebra' store) :
    ∀ {sort : Nat} (tree : (Space.Types.space (.data children fields sort)).Carrier),
      V carried realize world (latents.get sort) (passes sort)
        (Hom.comp (Space.Data.fold fields results sort) (Space.pair (Hom.constant _ _ tree) algebra))
        (Space.Data.fold fields results' sort (tree, algebra')) store := by
  intro sort tree
  change Tree (Children.signature children) _ sort at tree
  induction tree with
  | @node sort ctor field kids induction =>
      have layerHolds := V.layerFields realize world (fun child => results.getD child .unit)
        (fun child => results'.getD child .unit) latents.get passes store fields sort ctor field
        (fun index => Hom.comp (Space.Data.fold fields results (((Children.ctors children sort).get ctor).get index))
          (Space.pair (Hom.constant _ _ (kids index)) algebra))
        (fun index => Space.Data.fold fields results' (((Children.ctors children sort).get ctor).get index)
          (kids index, algebra')) induction
      have applied := V.algebraAt realize world (fun child => results.getD child .unit)
        (fun child => results'.getD child .unit) latents.get passes fields
        (fun sort => results.getD sort .unit) (fun sort => results'.getD sort .unit) latents.get passes
        mapped algebra algebra' store related sort store (world.refl store) _ _ layerHolds
      have same : Hom.comp (Space.Data.fold fields results sort)
          (Space.pair (Hom.constant _ _ (Probability.Tree.node ctor field kids)) algebra) =
          Values.applyFamily
            (Hom.comp (Space.Data.Fields.algebraAtHom (fun child => results.getD child .unit) fields
              (fun sort => results.getD sort .unit) sort) algebra)
            (Hom.comp (Space.Data.Fields.closeLayerHom (fun child => results.getD child .unit) fields sort)
              (Hom.comp (Space.sigmaMk _ ctor) (Space.pair (Hom.constant _ _ field)
                (Space.tuple fun index => Hom.comp
                  (Space.Data.fold fields results (((Children.ctors children sort).get ctor).get index))
                  (Space.pair (Hom.constant _ _ (kids index)) algebra))))) :=
        Hom.ext fun _ => rfl
      rw [same]
      exact applied

end RePPL.Ch.Meaning.Memo.Translate
