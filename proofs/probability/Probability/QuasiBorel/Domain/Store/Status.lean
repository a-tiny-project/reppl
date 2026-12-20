module

public import Probability.QuasiBorel.Domain.Sum

/-!
# The status of a cached entry

`Running + Ready A`: a cached entry is Running, with nothing yet, or Ready, with
a value of `A`. It is the same-tag sum over `ULift Bool`. The tag `true` is
Ready and carries `A`, and the tag `false` is Running and carries the nullary
product. Running and Ready are incomparable. It holds over any source and any
carrier universe, and is the one status convention of the stores.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Store

public section

universe u v

variable {Ω : Type u} {source : Source Ω}

/-- `Running + Ready A`: the tag `true` is Ready, with a value of `A`, and
`false` is Running. -/
@[expose] def status (A : Predomain.{u, v} source) : Predomain.{u, v} source :=
  Predomain.sigma (fun tag : ULift.{v} Bool => cond tag.down A
    (Predomain.pi (fun index : PEmpty.{v + 1} => PEmpty.elim (C := Predomain.{u, v} source) index)))

end

end Probability.QuasiBorel.Domain.Store
