module
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Choir.Semantics.Symbolic.Execution
public import RePPL.Ch.Exact.Table.Success
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Semantics.Symbolic.Placement

open RePPL.Ch RePPL.Ch.Syntax.Type

def _root_.RePPL.Choir.Semantics.Symbolic.Value.Store.Relocates (levels : Nat → Nat)
    (source target : Value.Store) : Prop :=
  ∀ level, target (levels level) = source level

theorem _root_.RePPL.Choir.Semantics.Symbolic.Value.Store.Relocates.read {levels : Nat → Nat}
    {source target : Value.Store} (related : source.Relocates levels target) (level : Nat)
    (ty : Ty) : target.read (levels level) ty = source.read level ty := by
  simp only [Value.Store.read, related level]

theorem _root_.RePPL.Choir.Semantics.Symbolic.Value.Store.Relocates.set {levels : Nat → Nat}
    {source target : Value.Store} (related : source.Relocates levels target)
    (injective : Function.Injective levels) (level : Nat) (entry : Value.Entry) :
    (source.set level entry).Relocates levels (target.set (levels level) entry) := by
  intro probe
  simp only [Value.Store.set, injective.eq_iff, related probe]

theorem _root_.RePPL.Choir.Semantics.Symbolic.Value.Store.Relocates.frame {levels : Nat → Nat}
    {source target : Value.Store} (related : source.Relocates levels target) {level : Nat}
    (outside : ∀ probe, levels probe ≠ level) (entry : Value.Entry) :
    source.Relocates levels (target.set level entry) := by
  intro probe
  simp only [Value.Store.set, ite_eq_right (outside probe), related probe]

@[trust_claim] theorem _root_.RePPL.Choir.Semantics.Symbolic.Value.Store.Relocates.freeze
    {levels : Nat → Nat} {prior current targetPrior targetCurrent : Value.Store}
    {next targetNext : Nat} (priorRelated : prior.Relocates levels targetPrior)
    (currentRelated : current.Relocates levels targetCurrent)
    (cut : ∀ level, levels level < targetNext ↔ level < next) :
    (prior.freeze current next).Relocates levels (targetPrior.freeze targetCurrent targetNext) := by
  intro level
  simp only [Value.Store.freeze, cut level, priorRelated level, currentRelated level]

def _root_.RePPL.Choir.Semantics.Symbolic.Value.Store.shift (offset : Nat)
    (source frame : Value.Store) : Value.Store :=
  fun level => if offset ≤ level then source (level - offset) else frame level

theorem _root_.RePPL.Choir.Semantics.Symbolic.Value.Store.shift_relocates (offset : Nat)
    (source frame : Value.Store) :
    source.Relocates (fun level => offset + level) (source.shift offset frame) := by
  intro level
  simp only [Value.Store.shift, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]

def insertLevels (cut offset level : Nat) : Nat := if level < cut then level else offset + level

theorem insertLevels.injective (cut offset : Nat) :
    Function.Injective (insertLevels cut offset) := by
  intro first second same
  unfold insertLevels at same
  split at same <;> split at same <;> omega

theorem insertLevels.allocation (cut offset : Nat) {level : Nat} (above : cut ≤ level) :
    insertLevels cut offset (level + 1) = insertLevels cut offset level + 1 := by
  simp only [insertLevels, ite_eq_right (by omega : ¬ level + 1 < cut),
    ite_eq_right (Nat.not_lt.mpr above), Nat.add_assoc]

theorem insertLevels.cut (cut offset : Nat) (level : Nat) :
    insertLevels cut offset level < insertLevels cut offset cut ↔ level < cut := by
  simp only [insertLevels, Nat.lt_irrefl, ↓reduceIte]
  split <;> omega

theorem insertLevels.gap (cut offset : Nat) {level : Nat} (low : cut ≤ level)
    (high : level < cut + offset) (probe : Nat) : insertLevels cut offset probe ≠ level := by
  unfold insertLevels
  split <;> omega

def _root_.RePPL.Choir.Semantics.Symbolic.Value.Store.insert (cut offset : Nat)
    (source frame : Value.Store) : Value.Store :=
  fun level =>
    if level < cut then source level
    else if cut + offset ≤ level then source (level - offset)
    else frame level

theorem _root_.RePPL.Choir.Semantics.Symbolic.Value.Store.insert_relocates (cut offset : Nat)
    (source frame : Value.Store) :
    source.Relocates (insertLevels cut offset) (source.insert cut offset frame) := by
  intro level
  by_cases below : level < cut
  · simp only [insertLevels, ite_eq_left below, Value.Store.insert]
  · simp only [insertLevels, ite_eq_right below, Value.Store.insert]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [Nat.add_sub_cancel_left]

structure Readable {ty : Ty} (value : Value ty) where
  concrete : Dialect.Value ty
  converted : Value ty
  reified : Convert.reify ty value = some concrete
  embedded : Convert.embed ty concrete = some converted

namespace Readable

def unit : Readable (ty := .unit) () := ⟨(), (), rfl, rfl⟩

def boolean (value : Bool) : Readable (ty := .bool) value := ⟨value, value, rfl, rfl⟩

def natural (value : Nat) : Readable (ty := .nat) value := ⟨value, value, rfl, rfl⟩

def product {left right : Ty} {first : Value left} {second : Value right} (head : Readable first)
    (tail : Readable second) : Readable (ty := .product left right) (first, second) where
  concrete := (head.concrete, tail.concrete)
  converted := (head.converted, tail.converted)
  reified := by
    simp only [Convert.reify, ty_walk, Convert.codecAlgebra]
    change (Convert.reify left first).bind _ = _
    rw [head.reified]
    change (Convert.reify right second).bind _ = _
    rw [tail.reified]
    rfl
  embedded := by
    simp only [Convert.embed, ty_walk, Convert.codecAlgebra]
    change (Convert.embed left head.concrete).bind _ = _
    rw [head.embedded]
    change (Convert.embed right tail.concrete).bind _ = _
    rw [tail.embedded]
    rfl

def inl {left right : Ty} {value : Value left} (readable : Readable value) :
    Readable (ty := .sum left right) (.inl value) where
  concrete := .inl readable.concrete
  converted := .inl readable.converted
  reified := by
    change (Convert.reify left value).map Sum.inl = _
    rw [readable.reified]
    rfl
  embedded := by
    change (Convert.embed left readable.concrete).map Sum.inl = _
    rw [readable.embedded]
    rfl

def inr {left right : Ty} {value : Value right} (readable : Readable value) :
    Readable (ty := .sum left right) (.inr value) where
  concrete := .inr readable.concrete
  converted := .inr readable.converted
  reified := by
    change (Convert.reify right value).map Sum.inr = _
    rw [readable.reified]
    rfl
  embedded := by
    change (Convert.embed right readable.concrete).map Sum.inr = _
    rw [readable.embedded]
    rfl

@[trust_claim] theorem freeze_read {ty : Ty} {value : Value ty} (readable : Readable value)
    {prior current : Value.Store} {next level : Nat} (high : next ≤ level)
    (read : current.read level ty = some value) :
    (prior.freeze current next).read level ty = some readable.converted :=
  Value.Store.freeze_read high read readable.reified readable.embedded

end Readable

structure StableReadable {ty : Ty} (value : Value ty) where
  conversion : Readable value
  stable : conversion.converted = value

namespace StableReadable

def unit : StableReadable (ty := .unit) () := ⟨Readable.unit, rfl⟩

def boolean (value : Bool) : StableReadable (ty := .bool) value := ⟨Readable.boolean value, rfl⟩

def natural (value : Nat) : StableReadable (ty := .nat) value := ⟨Readable.natural value, rfl⟩

def product {left right : Ty} {first : Value left} {second : Value right}
    (head : StableReadable first) (tail : StableReadable second) :
    StableReadable (ty := .product left right) (first, second) :=
  ⟨head.conversion.product tail.conversion, by
    change (head.conversion.converted, tail.conversion.converted) = (first, second)
    rw [head.stable, tail.stable]⟩

def inl {left right : Ty} {value : Value left} (readable : StableReadable value) :
    StableReadable (ty := .sum left right) (.inl value) :=
  ⟨readable.conversion.inl, congrArg Sum.inl readable.stable⟩

def inr {left right : Ty} {value : Value right} (readable : StableReadable value) :
    StableReadable (ty := .sum left right) (.inr value) :=
  ⟨readable.conversion.inr, congrArg Sum.inr readable.stable⟩

@[trust_claim] theorem freeze_read {ty : Ty} {value : Value ty} (readable : StableReadable value)
    {prior current : Value.Store} {next level : Nat} (high : next ≤ level)
    (read : current.read level ty = some value) :
    (prior.freeze current next).read level ty = some value := by
  simpa only [readable.stable] using readable.conversion.freeze_read high read

end StableReadable

def _root_.RePPL.Choir.Semantics.Symbolic.Value.Store.ReadableAt (store : Value.Store) (level : Nat)
    (ty : Ty) : Prop :=
  ∃ value, store.read level ty = some value ∧ Nonempty (StableReadable value)

theorem _root_.RePPL.Choir.Semantics.Symbolic.Value.Store.Relocates.readable {levels : Nat → Nat}
    {source target : Value.Store} (related : source.Relocates levels target) {level : Nat} {ty : Ty}
    (readable : source.ReadableAt level ty) : target.ReadableAt (levels level) ty := by
  obtain ⟨value, read, witness⟩ := readable
  exact ⟨value, (related.read level ty).trans read, witness⟩

@[trust_claim] theorem _root_.RePPL.Choir.Semantics.Symbolic.Value.Store.ReadableAt.freeze
    {current prior : Value.Store} {next level : Nat} {ty : Ty}
    (readable : current.ReadableAt level ty) (high : next ≤ level) :
    (prior.freeze current next).ReadableAt level ty := by
  obtain ⟨value, read, ⟨witness⟩⟩ := readable
  exact ⟨value, witness.freeze_read high read, ⟨witness⟩⟩

end RePPL.Choir.Semantics.Symbolic.Placement
