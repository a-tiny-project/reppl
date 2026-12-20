module

public import RePPL.Ch.Data.Codec
public import RePPL.Ch.Data.IndexedStore
import RePPL.Ch.Surface

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Data.IndexedStore

open Probability Syntax.Core Syntax.Type Syntax.Binding
open Meaning Meaning.Space.Types Meaning.Safe.Meaning Meaning.Safe.ClosedCall

variable {shape : Shape} {value word : Ty} (codec : Codec (.sum .unit value) word)

namespace Dense

def write : Val [value, .index shape, .tensor shape word] (.tensor shape word) :=
  let set := Surface.Derived.TabulateM.write (context := []) (shape := shape) (ty := word)
  ch% table, key, item ⊢ set table key (codec.encode (some item))

theorem write_safe : Safe (write codec (shape := shape)) Measure.Set.univ :=
  three_safe Fold.TabulateM.write_safe (one_safe codec.encodeSafe (Safe.inr (Safe.var _)))
    (Safe.var _) (Safe.var _)

theorem write_apply (s : (space (.tensor shape word)).Carrier) (i : Shape.Index shape)
    (v : (space value).Carrier) :
    meaning (write codec) (write_safe codec) (v, i, s, ()) =
      Fold.TabulateM.written s i (meaning codec.encode codec.encodeSafe (.inr v, ())) := by
  unfold write
  erw [three_apply Fold.TabulateM.write_safe (one_safe codec.encodeSafe (Safe.inr (Safe.var _)))
      (Safe.var _) (Safe.var _), one_apply codec.encodeSafe (Safe.inr (Safe.var _)),
    Safe.Rules.inr_apply _ _ (Safe.var _)]
  simp only [Safe.Values.var_apply, lookup]
  rfl

def read : Val [.index shape, .tensor shape word] (.sum .unit value) :=
  ch% table, key ⊢ codec.decode table[key]

theorem read_safe : Safe (read codec (shape := shape)) Measure.Set.univ :=
  one_safe codec.decodeSafe (Safe.tensorIndex (Safe.var _) (Safe.var _))

theorem read_apply (s : (space (.tensor shape word)).Carrier) (i : Shape.Index shape) :
    meaning (read codec) (read_safe codec) (i, s, ()) = meaning codec.decode codec.decodeSafe (s i, ()) := by
  erw [one_apply codec.decodeSafe (Safe.tensorIndex (Safe.var _) (Safe.var _)),
    Safe.Rules.tensorIndex_apply _ _ _ (Safe.var _) (Safe.var _)]
  simp only [Safe.Values.var_apply, lookup]
  rfl

end Dense

def denseWith (shape : Shape) (codec : Codec (.sum .unit value) word) : IndexedStore shape value where
  Store := .tensor shape word
  empty := ch% ⟨_ ↦ codec.encode none⟩
  read := Dense.read codec
  put := Dense.write codec
  emptySafe := Safe.tabulate (one_safe codec.encodeSafe (Safe.inl Safe.unit))
  readSafe := Dense.read_safe codec
  putSafe := Dense.write_safe codec
  readEmpty i := by
    erw [Dense.read_apply codec, Safe.Values.tabulate_apply _ _
      (one_safe codec.encodeSafe (Safe.inl Safe.unit)),
      one_apply codec.encodeSafe (Safe.inl Safe.unit),
      Safe.Rules.inl_apply _ _ Safe.unit, Safe.Rules.unit_apply, codec.roundtrip]
  readPut s i v j := by
    erw [Dense.read_apply codec, Dense.read_apply codec, Dense.write_apply codec, Fold.TabulateM.written_apply]
    cases Shape.indexEqual shape j i
    · rfl
    · exact codec.roundtrip (.inr v)

def dense (shape : Shape) (value : Ty) : IndexedStore shape value :=
  denseWith shape (Codec.identity (.sum .unit value))

end RePPL.Ch.Data.IndexedStore
