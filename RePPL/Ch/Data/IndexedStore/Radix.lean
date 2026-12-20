module

public import RePPL.Ch.Data.IndexedStore
public import RePPL.Ch.Data.RadixIndex
import RePPL.Ch.Surface

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Data.IndexedStore

open Probability Syntax.Core Syntax.Type
open Meaning Meaning.Space.Types Meaning.Safe.Meaning RadixMap

variable {shape : Shape} {bits : Shape.Index shape → List Bool}

def radixWith (value : Ty) (encoding : RadixKey.KeyEncoding (.index shape))
    (sound : encoding.Sound bits) : IndexedStore shape value where
  Store := RadixMap value
  empty := emptyVal
  read := ch% tree, key ⊢ lookup? tree (encoding.encode key)
  put := ch% tree, key, item ⊢ setOpt tree (encoding.encode key) (some item)
  emptySafe := emptyVal_safe
  readSafe := lookup?_safe (Safe.var _) (sound.safe (Safe.var _))
  putSafe := setOpt_safe (Safe.var _) (sound.safe (Safe.var _)) (Safe.inr (Safe.var _))
  readEmpty i := by
    erw [lookup?_apply _ (Safe.var _) (sound.safe (Safe.var _)), Safe.Values.var_apply]
    change lookupHost (meaning (emptyVal (context := []) (τ := value)) emptyVal_safe ()) _ = _
    erw [emptyVal_apply]
    exact lookupRev_empty _
  readPut s i v j := by
    erw [lookup?_apply _ (Safe.var _) (sound.safe (Safe.var _)),
      lookup?_apply _ (Safe.var _) (sound.safe (Safe.var _)),
      sound.apply _ (Safe.var _), sound.apply _ (Safe.var _)]
    simp only [Safe.Values.var_apply, lookup]
    erw [setOpt_apply _ (Safe.var _) (sound.safe (Safe.var _)) (Safe.inr (Safe.var _)),
      sound.apply _ (Safe.var _), Safe.Rules.inr_apply _ _ (Safe.var _)]
    simp only [Safe.Values.var_apply, lookup]
    cases same : Shape.indexEqual shape j i with
    | true =>
      erw [Shape.indexEqual_iff.mp same]
      exact lookupRev_setOptRev_same _ _ _
    | false =>
      refine lookupRev_setOptRev_ne _ _ _ _ fun rev => ?_
      have eq := sound.injective j i trivial trivial (List.reverse_inj.mp rev)
      exact Bool.false_ne_true (same.symm.trans (Shape.indexEqual_iff.mpr eq))

def radix (n : Nat) (value : Ty) : IndexedStore [n] value :=
  radixWith value (RadixKey.binaryIndex n) (RadixKey.binaryIndex_sound n)

end RePPL.Ch.Data.IndexedStore
