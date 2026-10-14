import RePPL.Ch.HigherOrder.Types
import Problib.Countable.Bijection
import Problib.Measure.Product.Countable
import Init.Data.Char.Lemmas
import RePPL.Ch.TypeNotation
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.HigherOrder

open Problib

/-- Zero terminates the list and successors distinguish every encoded character. -/
def characterCode : List Char → Nat
  | [] => 0
  | head :: tail => Nat.succ (Countable.Pair.encode (head.toNat, characterCode tail))

@[trust_claim] theorem characterCode_injective : Function.Injective characterCode := by
  intro left
  induction left with
  | nil =>
      intro right equal
      cases right with
      | nil => rfl
      | cons head tail => exact False.elim (Nat.noConfusion equal)
  | cons head tail induction =>
      intro right equal
      cases right with
      | nil => exact False.elim (Nat.noConfusion equal)
      | cons other rest =>
          have pairEqual := Countable.Pair.encode_injective (Nat.succ.inj equal)
          have headEqual := Char.toNat_inj.mp (congrArg Prod.fst pairEqual)
          have tailEqual := induction (congrArg Prod.snd pairEqual)
          cases headEqual
          cases tailEqual
          rfl

/-- Strings inherit countability from their exact character lists. -/
def atomCode (value : String) : Nat := characterCode value.toList

@[trust_claim] theorem atomCode_injective : Function.Injective atomCode := by
  intro left right equal
  exact String.toList_injective (characterCode_injective equal)

/-- The deterministic operation is exactly the existing Church atom comparison. -/
def atomEqual (left right : String) : Bool := (String.decEq left right).decide

/-- Countability makes equality jointly measurable in the two discrete atom inputs. -/
@[trust_claim] theorem atomEqual_measurable :
    Measure.MeasurableMap
      (Measure.Space.product (Measure.Space.discrete String) (Measure.Space.discrete String))
      (Measure.Space.discrete Bool) (fun pair => atomEqual pair.1 pair.2) :=
  Measure.MeasurableMap.uncurry_of_countable_first atomCode atomCode_injective
    (fun _ _ _ => trivial)

/-- Atom equality preserves random elements without a measurability premise. -/
@[trust_claim] noncomputable def atomEq :
    QuasiBorel.Hom (QuasiBorel.Space.product (space (ty% String)) (space (ty% String))) (space (ty% 𝔹)) where
  toFun := fun pair => atomEqual pair.1 pair.2
  map_random := by
    intro random accepted
    exact Measure.MeasurableMap.comp atomEqual_measurable
      (Measure.Space.pair_measurable accepted.1 accepted.2)

/-- Equality of naturals is jointly measurable in the two discrete inputs. -/
@[trust_claim] theorem natEqual_measurable :
    Measure.MeasurableMap
      (Measure.Space.product (Measure.Space.discrete Nat) (Measure.Space.discrete Nat))
      (Measure.Space.discrete Bool) (fun pair => Nat.beq pair.1 pair.2) :=
  Measure.MeasurableMap.uncurry_of_countable_first id (fun _ _ equal => equal)
    (fun _ _ _ => trivial)

/-- Equality of naturals preserves random elements without a measurability premise. -/
@[trust_claim] noncomputable def natEq :
    QuasiBorel.Hom (QuasiBorel.Space.product (space (ty% ℕ)) (space (ty% ℕ))) (space (ty% 𝔹)) where
  toFun := fun pair => Nat.beq pair.1 pair.2
  map_random := by
    intro random accepted
    exact Measure.MeasurableMap.comp natEqual_measurable
      (Measure.Space.pair_measurable accepted.1 accepted.2)

/-- A row of two naturals is jointly measurable in its discrete inputs. -/
@[trust_claim] theorem natRow_measurable {α : Type} (row : Nat → Nat → α) :
    Measure.MeasurableMap
      (Measure.Space.product (Measure.Space.discrete Nat) (Measure.Space.discrete Nat))
      (Measure.Space.discrete α) (fun pair => row pair.1 pair.2) :=
  Measure.MeasurableMap.uncurry_of_countable_first id (fun _ _ equal => equal)
    (fun _ _ _ => trivial)

/-- Addition of naturals preserves random elements. -/
@[trust_claim] noncomputable def natAdd :
    QuasiBorel.Hom (QuasiBorel.Space.product (space (ty% ℕ)) (space (ty% ℕ))) (space (ty% ℕ)) where
  toFun := fun pair => Nat.add pair.1 pair.2
  map_random := by
    intro random accepted
    exact Measure.MeasurableMap.comp (natRow_measurable Nat.add)
      (Measure.Space.pair_measurable accepted.1 accepted.2)

/-- Truncated subtraction of naturals preserves random elements. -/
@[trust_claim] noncomputable def natSub :
    QuasiBorel.Hom (QuasiBorel.Space.product (space (ty% ℕ)) (space (ty% ℕ))) (space (ty% ℕ)) where
  toFun := fun pair => Nat.sub pair.1 pair.2
  map_random := by
    intro random accepted
    exact Measure.MeasurableMap.comp (natRow_measurable Nat.sub)
      (Measure.Space.pair_measurable accepted.1 accepted.2)

/-- The strict order of naturals preserves random elements. -/
@[trust_claim] noncomputable def natLt :
    QuasiBorel.Hom (QuasiBorel.Space.product (space (ty% ℕ)) (space (ty% ℕ))) (space (ty% 𝔹)) where
  toFun := fun pair => Nat.blt pair.1 pair.2
  map_random := by
    intro random accepted
    exact Measure.MeasurableMap.comp (natRow_measurable Nat.blt)
      (Measure.Space.pair_measurable accepted.1 accepted.2)

/-- Indices of a shape are countable, through their nested coordinates. -/
def indexCode : (shape : Shape) → Shape.Index shape → Nat
  | [], _ => 0
  | _ :: rest, index => Countable.Pair.encode (index.1.val, indexCode rest index.2)

@[trust_claim] theorem indexCode_injective : (shape : Shape) → Function.Injective (indexCode shape)
  | [], _, _, _ => rfl
  | _ :: rest, _, _, equal => by
      have pairEqual := Countable.Pair.encode_injective equal
      exact Prod.ext (Fin.ext (congrArg Prod.fst pairEqual))
        (indexCode_injective rest (congrArg Prod.snd pairEqual))

/-- Countability makes index equality jointly measurable in the two discrete
index inputs. -/
@[trust_claim] theorem indexEqual_measurable (shape : Shape) :
    Measure.MeasurableMap
      (Measure.Space.product (Measure.Space.discrete (Shape.Index shape))
        (Measure.Space.discrete (Shape.Index shape)))
      (Measure.Space.discrete Bool) (fun pair => Shape.indexEqual shape pair.1 pair.2) :=
  Measure.MeasurableMap.uncurry_of_countable_first (indexCode shape) (indexCode_injective shape)
    (fun _ _ _ => trivial)

/-- Index equality preserves random elements without a measurability premise. -/
@[trust_claim] noncomputable def indexEq (shape : Shape) :
    QuasiBorel.Hom (QuasiBorel.Space.product (space (.index shape)) (space (.index shape)))
      (space (ty% 𝔹)) where
  toFun := fun pair => Shape.indexEqual shape pair.1 pair.2
  map_random := by
    intro random accepted
    exact Measure.MeasurableMap.comp (indexEqual_measurable shape)
      (Measure.Space.pair_measurable accepted.1 accepted.2)

/-- Every function out of a shape's indices is a QBS morphism. A random index
takes countably many values, each on a measurable piece of the source, and the
function is constant on each piece. -/
@[trust_claim] noncomputable def ofIndex {shape : Shape} {codomain : QuasiBorel.Space randomSource}
    (function : Shape.Index shape → codomain.Carrier) :
    QuasiBorel.Hom (space (.index shape)) codomain where
  toFun := function
  map_random := by
    classical
    intro random accepted
    let piece := fun seed => indexCode shape (random seed)
    let entry := fun code : Nat =>
      if found : ∃ index, indexCode shape index = code then function (Classical.choose found)
      else function (random Real.Construction.Dedekind.zero)
    have partition : randomSource.Partition piece := fun code =>
      accepted (set := fun index => indexCode shape index = code) trivial
    have pieces := codomain.piecewise partition (fun code => codomain.constant (entry code))
    have agree : (fun seed => entry (piece seed)) = fun seed => function (random seed) := by
      funext seed
      have found : ∃ index, indexCode shape index = piece seed := ⟨random seed, rfl⟩
      show (if found : _ then _ else _) = _
      split
      · rename_i chosen
        rw [indexCode_injective shape (Classical.choose_spec chosen)]
      · exact absurd found ‹_›
    rw [← agree]
    exact pieces

/-- A checked operation is a morphism because each index domain is finite.
The curried map is a function out of indices into functions out of indices. -/
@[trust_claim] noncomputable def indexArith {n m : Nat} (op : IndexArith) :
    QuasiBorel.Hom (QuasiBorel.Space.product (space (.index [n])) (space (.index [m])))
      (space (Checked n)) :=
  QuasiBorel.Space.uncurry (ofIndex fun left => ofIndex fun right => op.eval left right)

end RePPL.Ch.HigherOrder
