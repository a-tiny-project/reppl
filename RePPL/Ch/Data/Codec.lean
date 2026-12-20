module

public import RePPL.Ch.Meaning.Rewrite
public import RePPL.Ch.Meaning.Safe.ClosedCall
import RePPL.Ch.Surface
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Data

open Probability Syntax.Core Syntax.Type Syntax.Binding
open Meaning Meaning.Space.Types Meaning.Safe.Meaning Meaning.Safe.ClosedCall

structure Codec (logical physical : Ty) where
  encode : Val [logical] physical
  decode : Val [physical] logical
  encodeSafe : Safe encode Measure.Set.univ
  decodeSafe : Safe decode Measure.Set.univ
  roundtrip : ∀ x, meaning decode decodeSafe (meaning encode encodeSafe (x, ()), ()) = x

namespace Codec

variable {context : Ctx} {a b c : Ty}

def identity (a : Ty) : Codec a a where
  encode := ch% value ⊢ value
  decode := ch% value ⊢ value
  encodeSafe := Safe.var _
  decodeSafe := Safe.var _
  roundtrip _ := by
    erw [Safe.Values.var_apply, Safe.Values.var_apply]
    rfl

def andThen (f : Codec a b) (g : Codec b c) : Codec a c where
  encode := one g.encode f.encode
  decode := one f.decode g.decode
  encodeSafe := one_safe g.encodeSafe f.encodeSafe
  decodeSafe := one_safe f.decodeSafe g.decodeSafe
  roundtrip x := by
    erw [one_apply f.decodeSafe g.decodeSafe,
      one_apply g.encodeSafe f.encodeSafe, g.roundtrip, f.roundtrip]

@[trust_claim] theorem refines (f : Codec a b) {value : Val context a} (safe : Safe value Measure.Set.univ) :
    Rewrite.LawRefines value (one f.decode (one f.encode value)) := by
  apply Rewrite.LawRefines.of_meaning_eq safe (one_safe f.decodeSafe (one_safe f.encodeSafe safe))
  apply Probability.QuasiBorel.Hom.ext
  intro input
  erw [one_apply f.decodeSafe (one_safe f.encodeSafe safe),
    one_apply f.encodeSafe safe, f.roundtrip]

end Codec
end RePPL.Ch.Data
