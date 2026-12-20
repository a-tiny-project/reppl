module

public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Ch.Meaning.RecursiveRead
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation

open Probability

variable {context : Syntax.Core.Ctx} {key result rankTy : Syntax.Type.Ty}
  (environment : Carrier.Space.FirstOrderContext context)
  (keyed : Syntax.Core.Key key) (output : Syntax.FirstOrder result)
  (order : Syntax.Core.RankType rankTy) (rank : Syntax.Core.Val [key] rankTy)
  (body : Syntax.Core.Code (key :: .arrow key (.sum .unit result) :: context) .prob result)
  (interpretation : FirstOrderInterpretation environment (.memo keyed output)
    (.memRec keyed order rank body))

/-- The body kernel at an outer input, on raw keys and masked tables. -/
noncomputable def recursiveBody (input : Syntax.Core.Env Carrier.Base.base context) :=
  QuasiBorel.Probability.recursiveBodyKernel
    (keyed.enumeration Carrier.Base.base).encode (Space.Countable.encode_injective keyed)
    keyed.firstOrder.standardBorel output.standardBorel Measure.StandardBorel.unit
    (QuasiBorel.Hom.constant _ (Region.space (Measure.Set.univ : Region context))
      (⟨FirstOrder.Values.ofAtomicEnvironmentHom environment input, trivial⟩ :
        (Region.space (Measure.Set.univ : Region context)).Carrier))
    (Space.RecursiveMemo.body keyed output
      (QuasiBorel.Hom.comp (meaningOn body _ interpretation.safe.memRec_body)
        (Region.foldMap (Measure.Set.univ : Region context) (.arrow key (.sum .unit result)) key)))

/-- The raw recursive body is the ordinary interpretation of its source body. -/
@[trust_claim] theorem recursiveBody_apply
    (bodyMeaning : FirstOrderInterpretation
      (.cons keyed.firstOrder (.cons (.memo keyed (.sum .unit output)) environment)) output body)
    (input : Syntax.Core.Env Carrier.Base.base context)
    (point : key.denote Carrier.Base.base)
    (lower : Measure.Kernel.Masked (key.denote Carrier.Base.base) (result.denote Carrier.Base.base)) :
    recursiveBody environment keyed output order rank body interpretation input (point, lower, ()) =
      bodyMeaning.kernel (point, lower, input) := by
  rw [kernel_apply, Meaning.meaning_apply]
  rfl

/-- The complete table law of a recursive memo binder. -/
@[trust_claim] theorem kernel_memRec_isLayered (input : Syntax.Core.Env Carrier.Base.base context) :
    Measure.Kernel.IsLayered (order.order Carrier.Base.base)
      (fun point => rank.evalV Carrier.Base.base (point, ()))
      (recursiveBody environment keyed output order rank body interpretation input) ()
      (interpretation.kernel input) := by
  erw [kernel_apply, Meaning.meaning_apply, memRecOn_apply]
  exact Space.RecursiveMemo.value_isLayered keyed output _ _ _ _

section Layered

variable {environment keyed order rank body}
  {memo : Syntax.FirstOrder (.arrow key result)}
  (interpretation : FirstOrderInterpretation environment memo (.memRec keyed order rank body))

/-- The table law of a recursive memo binder, read off its interpretation. -/
abbrev Layered (input : Syntax.Core.Env Carrier.Base.base context) : Prop :=
  Measure.Kernel.IsLayered (order.order Carrier.Base.base)
    (fun point => rank.evalV Carrier.Base.base (point, ()))
    (recursiveBody environment keyed memo.memo_result order rank body interpretation input) ()
    (interpretation.kernel input)

/-- A recursive memo binder's table has its layered law. -/
@[trust_claim] theorem layered (input : Syntax.Core.Env Carrier.Base.base context) :
    interpretation.Layered input :=
  kernel_memRec_isLayered environment keyed memo.memo_result order rank body interpretation input

end Layered

/-- The layered probability law determines the whole table, not only its marginals. -/
@[trust_claim] theorem kernel_memRec_unique (input : Syntax.Core.Env Carrier.Base.base context)
    (other : Measure.Measure (Measure.Space.pi fun _ : key.denote Carrier.Base.base => output.space))
    (probability : other.IsProbability)
    (layered : Measure.Kernel.IsLayered (order.order Carrier.Base.base)
      (fun point => rank.evalV Carrier.Base.base (point, ()))
      (recursiveBody environment keyed output order rank body interpretation input) () other) :
    other = interpretation.kernel input :=
  layered.ext (kernel_memRec_isLayered environment keyed output order rank body interpretation input)
    probability (interpretation.kernel_isProbability input)

/-- Given the lower table, one entry has its body's law. -/
@[trust_claim] theorem kernel_memRec_conditional (input : Syntax.Core.Env Carrier.Base.base context)
    (point : key.denote Carrier.Base.base)
    {function : result.denote Carrier.Base.base → Real.ENNReal}
    (measurable : Measure.ENNRealMeasurable output.space function)
    {test : Measure.Kernel.Masked (key.denote Carrier.Base.base)
      (result.denote Carrier.Base.base) → Real.ENNReal}
    (testMeasurable : Measure.ENNRealMeasurable
      (Measure.Kernel.maskedSpace (key.denote Carrier.Base.base) output.space) test) :
    Measure.lintegral (interpretation.kernel input) (fun table =>
      Real.ENNReal.mul
        (test (Measure.Kernel.lowerTable (order.order Carrier.Base.base)
          (fun point => rank.evalV Carrier.Base.base (point, ()))
          (rank.evalV Carrier.Base.base (point, ())) table)) (function (table point))) =
    Measure.lintegral (interpretation.kernel input) (fun table =>
      Real.ENNReal.mul
        (test (Measure.Kernel.lowerTable (order.order Carrier.Base.base)
          (fun point => rank.evalV Carrier.Base.base (point, ()))
          (rank.evalV Carrier.Base.base (point, ())) table))
        (Measure.lintegral
          (recursiveBody environment keyed output order rank body interpretation input
            (point, Measure.Kernel.lowerTable (order.order Carrier.Base.base)
              (fun point => rank.evalV Carrier.Base.base (point, ()))
              (rank.evalV Carrier.Base.base (point, ())) table, ())) function)) :=
  (kernel_memRec_isLayered environment keyed output order rank body interpretation input).lintegral_coordinate point measurable testMeasurable

end RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation
