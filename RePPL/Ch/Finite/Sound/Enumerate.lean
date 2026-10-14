import Problib.FiniteEnumeration
import RePPL.Ch.Finite.Representation
import RePPL.Ch.Finite.Phrase
import RePPL.Ch.Memo
import Trust.Claim

/-! # A finite index is listed once and completely

The evaluator sums a superposition over the list `enumerate` gives, and
the semantics sums it over the naturals, reading each through the index's
enumeration. The two sums agree because the list names every
inhabitant exactly once: a natural that decodes to an inhabitant meets that
inhabitant once in the list, and a natural that decodes to nothing meets none.

`embed` is a bijection at countable types, so the list of represented
inhabitants embeds to a list of real inhabitants with the same two properties.
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite

open RePPL.Ch.Semantics
open Problib.Measure Problib.Real Problib.Probability
open Problib

/-! ### Lists of products -/

private theorem nodup_map {α β : Type} {values : List α} (nodup : values.Nodup)
    {function : α → β} (injective : ∀ {left right}, function left = function right → left = right) :
    (values.map function).Nodup :=
  List.pairwise_map.mpr (nodup.imp fun different same => different (injective same))

private theorem singletons_nodup {α β : Type} {values : List α} (nodup : values.Nodup)
    (function : α → β) (injective : ∀ {left right}, function left = function right → left = right) :
    (values.flatMap fun value => [function value]).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun _ _ => List.pairwise_singleton _ _, ?_⟩
  refine nodup.imp fun different => ?_
  intro first firstMember second secondMember equal
  rw [List.mem_singleton] at firstMember secondMember
  subst firstMember secondMember
  exact different (injective equal)

private theorem lists_singletons {α β : Type} {values : List α}
    (lists : FiniteEnumeration values)
    (function : α → β)
    (injective : ∀ {left right}, function left = function right → left = right)
    (onto : ∀ value, ∃ source, function source = value) :
    FiniteEnumeration (values.flatMap fun value => [function value]) where
  nodup := singletons_nodup lists.nodup function injective
  complete := by
    intro value
    obtain ⟨source, rfl⟩ := onto value
    exact List.mem_flatMap.mpr ⟨source, lists.complete source, List.mem_singleton_self _⟩

private theorem finProduct_lists {α : Type} {values : List α} (lists : FiniteEnumeration values) :
    (extent : Nat) → FiniteEnumeration (Shape.finProduct (fun value => [value])
      (fun source continuation => source.flatMap continuation) extent fun _ => values)
  | 0 => by
      refine ⟨List.pairwise_singleton _ _, fun table => ?_⟩
      have empty : table = fun coordinate => coordinate.elim0 :=
        funext fun coordinate => coordinate.elim0
      rw [empty]
      exact List.mem_singleton_self _
  | extent + 1 => by
      have tails := finProduct_lists lists extent
      constructor
      · refine List.pairwise_flatMap.mpr ⟨fun head _ => singletons_nodup tails.nodup _
          fun equal => funext fun coordinate => congrFun equal coordinate.succ, ?_⟩
        refine lists.nodup.imp fun different => ?_
        intro first firstMember second secondMember equal
        obtain ⟨_, _, firstEqual⟩ := List.mem_flatMap.mp firstMember
        obtain ⟨_, _, secondEqual⟩ := List.mem_flatMap.mp secondMember
        rw [List.mem_singleton] at firstEqual secondEqual
        subst firstEqual secondEqual
        exact different (congrFun equal 0)
      · intro table
        refine List.mem_flatMap.mpr ⟨table 0, lists.complete _, ?_⟩
        refine List.mem_flatMap.mpr ⟨fun coordinate => table coordinate.succ,
          tails.complete _, ?_⟩
        rw [List.mem_singleton]
        funext coordinate
        cases coordinate using Fin.cases <;> rfl

private theorem product_lists {α : Type} {values : List α} (lists : FiniteEnumeration values) :
    (shape : Shape) → FiniteEnumeration (Shape.product (fun value => [value])
      (fun source continuation => source.flatMap continuation) shape fun _ => values)
  | [] =>
      lists_singletons lists (fun value (_ : Shape.Index ([] : Shape)) => value)
        (fun equal => congrFun equal ())
        (fun table => ⟨table (), funext fun _ => rfl⟩)
  | extent :: rest =>
      lists_singletons (finProduct_lists (product_lists lists rest) extent)
        (fun table (index : Shape.Index (extent :: rest)) => table index.1 index.2)
        (fun equal => funext fun coordinate => funext fun index =>
          congrFun equal (coordinate, index))
        (fun table => ⟨fun coordinate index => table (coordinate, index), rfl⟩)

/-- The evaluator's enumeration of an index lists every inhabitant once. -/
@[trust_claim] theorem enumerate_lists : {ty : Ty} → (countable : Countable ty) →
    {values : List (ty.denote base)} → enumerate countable = some values →
    FiniteEnumeration values
  | _, .unit, _, listed => by
      cases listed
      exact ⟨List.pairwise_singleton _ _, fun _ => List.mem_singleton_self _⟩
  | _, .bool, _, listed => by
      cases listed
      exact ⟨FiniteKey.keys_nodup base .bool, fun value => by cases value <;> simp⟩
  | _, .nat, _, listed => by cases listed
  | _, .index shape, _, listed => by
      cases listed
      exact ⟨FiniteKey.keys_nodup base (.index shape), Shape.mem_enumerate shape⟩
  | _, .product left right, _, listed => by
      simp only [enumerate, Option.bind_eq_some_iff, Option.map_eq_some_iff] at listed
      obtain ⟨lefts, leftListed, rights, rightListed, rfl⟩ := listed
      have leftLists := enumerate_lists left leftListed
      have rightLists := enumerate_lists right rightListed
      constructor
      · refine List.pairwise_flatMap.mpr ⟨fun _ _ => ?_, ?_⟩
        · exact List.pairwise_map.mpr (rightLists.nodup.imp
            fun different same => different (congrArg Prod.snd same))
        · refine leftLists.nodup.imp fun different => ?_
          intro first firstMember second secondMember same
          obtain ⟨_, _, firstEqual⟩ := List.mem_map.mp firstMember
          obtain ⟨_, _, secondEqual⟩ := List.mem_map.mp secondMember
          rw [← firstEqual, ← secondEqual] at same
          exact different (congrArg Prod.fst same)
      · intro value
        exact List.mem_flatMap.mpr ⟨value.1, leftLists.complete _,
          List.mem_map.mpr ⟨value.2, rightLists.complete _, rfl⟩⟩
  | _, .sum left right, _, listed => by
      simp only [enumerate, Option.bind_eq_some_iff, Option.map_eq_some_iff] at listed
      obtain ⟨lefts, leftListed, rights, rightListed, rfl⟩ := listed
      have leftLists := enumerate_lists left leftListed
      have rightLists := enumerate_lists right rightListed
      constructor
      · refine List.nodup_append.mpr ⟨nodup_map leftLists.nodup Sum.inl.inj,
          nodup_map rightLists.nodup Sum.inr.inj, ?_⟩
        intro first firstMember second secondMember same
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp firstMember
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp secondMember
        cases same
      · intro value
        cases value with
        | inl value =>
            exact List.mem_append_left _ (List.mem_map.mpr ⟨value, leftLists.complete _, rfl⟩)
        | inr value =>
            exact List.mem_append_right _ (List.mem_map.mpr ⟨value, rightLists.complete _, rfl⟩)
  | _, .tensor shape element, _, listed => by
      simp only [enumerate, Option.map_eq_some_iff] at listed
      obtain ⟨elements, elementListed, rfl⟩ := listed
      exact product_lists (enumerate_lists element elementListed) shape

/-- Embedding a complete list of represented inhabitants of a countable type
gives a complete list of its real inhabitants. -/
@[trust_claim] theorem lists_embed {ty : Ty} (countable : Countable ty) {values : List (ty.denote base)}
    (lists : FiniteEnumeration values) :
    FiniteEnumeration (values.map (embed countable.firstOrder)) where
  nodup := nodup_map lists.nodup fun {left right} equal => by
    have back := congrArg (recast countable.key) equal
    rwa [recast_embed, recast_embed] at back
  complete := fun value => List.mem_map.mpr ⟨recast countable.key value,
    lists.complete _, embed_recast countable.key countable.firstOrder value⟩

/-! ### Series over an enumeration -/

/-- The sum of a list of extended reals. -/
def listSum (values : List ENNReal) : ENNReal :=
  values.foldr ENNReal.add ENNReal.zero

private theorem listSum_zero {α : Type} (values : List α) :
    listSum (values.map fun _ => ENNReal.zero) = ENNReal.zero := by
  induction values with
  | nil => rfl
  | cons _ _ induction =>
      change ENNReal.add ENNReal.zero (listSum _) = _
      rw [induction, ENNReal.add_zero]

private theorem listSum_single {α : Type} {values : List α} (nodup : values.Nodup)
    {chosen : α} (member : chosen ∈ values) (function : α → ENNReal) :
    listSum (values.map fun value =>
        @ite _ (chosen = value) (Classical.propDecidable _) (function value) ENNReal.zero) =
      function chosen := by
  induction values with
  | nil => cases member
  | cons head tail induction =>
      change ENNReal.add _ (listSum _) = _
      dsimp only
      have tailNodup := (List.nodup_cons.mp nodup).2
      by_cases equal : chosen = head
      · subst equal
        rw [ite_eq_left rfl]
        have away : ∀ value ∈ tail,
            @ite _ (chosen = value) (Classical.propDecidable _) (function value) ENNReal.zero =
              ENNReal.zero := fun value valueMember =>
          ite_eq_right fun (same : chosen = value) => (List.nodup_cons.mp nodup).1 (same ▸ valueMember)
        rw [List.map_congr_left away, listSum_zero, ENNReal.add_zero]
      · rw [ite_eq_right equal, ENNReal.zero_add]
        exact induction tailNodup (List.mem_of_ne_of_mem equal member)

private theorem tsum_listSum {α : Type} (values : List α) (series : α → Nat → ENNReal) :
    ENNReal.tsum (fun index => listSum (values.map fun value => series value index)) =
      listSum (values.map fun value => ENNReal.tsum (series value)) := by
  induction values with
  | nil => exact ENNReal.tsum_zero
  | cons head tail induction =>
      change ENNReal.tsum (fun index =>
          ENNReal.add (series head index) (listSum (tail.map fun value => series value index))) =
        ENNReal.add _ (listSum _)
      rw [ENNReal.tsum_add, induction]

/-- A series over the naturals, reading each through an enumeration, is the
finite sum over a list that names every inhabitant once. -/
@[trust_claim] theorem tsum_decode {γ : Type} (enumeration : Enumeration γ) {values : List γ}
    (lists : FiniteEnumeration values) (function : γ → ENNReal) :
    ENNReal.tsum (fun index => match enumeration.decode index with
      | some value => function value
      | none => ENNReal.zero) = listSum (values.map function) := by
  have pointwise : ∀ index, (match enumeration.decode index with
      | some value => function value
      | none => ENNReal.zero) =
      listSum (values.map fun value =>
        ENNReal.single (enumeration.encode value) (function value) index) := by
    intro index
    cases decoded : enumeration.decode index with
    | none =>
        have away : ∀ value ∈ values,
            ENNReal.single (enumeration.encode value) (function value) index = ENNReal.zero := by
          intro value _
          apply ite_eq_right
          intro same
          rw [same, enumeration.decode_encode] at decoded
          cases decoded
        rw [List.map_congr_left away, listSum_zero]
    | some chosen =>
        have encoded := enumeration.encode_decode index chosen decoded
        subst encoded
        have agree : ∀ value ∈ values,
            ENNReal.single (enumeration.encode value) (function value)
                (enumeration.encode chosen) =
              @ite _ (chosen = value) (Classical.propDecidable _) (function value)
                ENNReal.zero := by
          intro value _
          unfold ENNReal.single
          by_cases same : chosen = value
          · rw [ite_eq_left (congrArg enumeration.encode same), ite_eq_left same]
          · rw [ite_eq_right same, ite_eq_right]
            intro codes
            apply same
            have back := congrArg enumeration.decode codes
            rw [enumeration.decode_encode, enumeration.decode_encode] at back
            exact Option.some.inj back
        rw [List.map_congr_left agree, listSum_single lists.nodup (lists.complete chosen)]
  rw [ENNReal.tsum_congr pointwise, tsum_listSum]
  congr 1
  apply List.map_congr_left
  intro value _
  exact ENNReal.tsum_single _ _

/-! ### Finite superpositions -/

/-- A defined partial superposition ran its body at every listed value, and is
the sum of the tables those values gave. -/
@[trust_claim] theorem superposeTable?_rows {α β : Type} (family : β → Option (Table α))
    (values : List β) {table : Table α}
    (defined : superposeTable? family values = some table) :
    ∃ kernel : β → Table α,
      (∀ value ∈ values, family value = some (kernel value)) ∧
        table = superposeTable kernel values := by
  have rows : ∀ (values : List β) {table : Table α},
      superposeTable? family values = some table →
      ∀ value ∈ values, ∃ inner, family value = some inner := by
    intro values
    induction values with
    | nil => intro _ _ value member; cases member
    | cons head tail induction =>
        intro table defined value member
        cases tail with
        | nil =>
            rw [List.mem_singleton] at member
            subst member
            exact ⟨table, defined⟩
        | cons next rest =>
            simp only [superposeTable?, Option.bind_eq_some_iff,
              Option.map_eq_some_iff] at defined
            obtain ⟨headMeasure, headFound, tailMeasure, tailFound, _⟩ := defined
            cases member with
            | head => exact ⟨headMeasure, headFound⟩
            | tail _ member => exact induction tailFound value member
  have kernelRows : ∀ value ∈ values,
      family value = some ((family value).getD 0) := by
    intro value member
    obtain ⟨inner, found⟩ := rows values defined value member
    rw [found]
    rfl
  refine ⟨fun value => (family value).getD 0, kernelRows, ?_⟩
  exact Option.some.inj (defined.symm.trans
    (superposeTable?_of_rows family _ values kernelRows))

end RePPL.Ch.Finite
