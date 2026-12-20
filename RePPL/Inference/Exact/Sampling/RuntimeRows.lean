module

public import RePPL.Ch.Syntax.Core
public import RePPL.Ch.Syntax.Type.Fold
public import RePPL.Inference.Exact.Blocks.TableBlock
public import RePPL.Inference.Exact.Blocks.RuntimeBlock
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Enumerate

open Ch Ch.Syntax.Core Ch.Syntax.Type.Fold Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Exact.Encoded

namespace Point

def _root_.RePPL.Inference.Exact.Enumerate.Discrete.Point.inferAlgebra
    (layer : (ty : Ty) → Option (Exact.Enumerate.Discrete.Point ty)) :
    TyFold.Lazy.Algebra (fun ty => Option (Exact.Enumerate.Discrete.Point ty)) (fun _ => Unit)
      (fun _ => Unit) where
  unit := some ⟨fun {context} => (ch% () : Val context .unit), rfl⟩
  bool := some ⟨fun {context} => (ch% false : Val context .bool), rfl⟩
  nat := some ⟨fun {context} => (ch% 0 : Val context .nat), rfl⟩
  atom := some ⟨fun {context} => (ch% "" : Val context .atom), rfl⟩
  real domain := some ⟨.rat domain domain.witness, rfl⟩
  index shape := (Exact.Enumerate.Discrete.firstIndex? shape).map fun witness =>
    ⟨fun {context} => (ch% (witness : Fin shape) : Val context (.index shape)), rfl⟩
  product left right onLeft onRight := do
    let first ← onLeft ()
    let second ← onRight ()
    return ⟨fun {context} => ch% (first.value, second.value), fun {context} => by
      have firstPure := first.pure (context := context)
      have secondPure := second.pure (context := context)
      simp only [Core.Pure] at firstPure secondPure
      simp [Core.Pure, Phrase.admitted, firstPure, secondPure]⟩
  sum left right onLeft onRight :=
    if total : (left.total && right.total) = true then
      match onLeft (), onRight () with
      | some first, _ =>
          some ⟨fun {context} => ch% inl first.value, fun {context} => by
            have firstPure := first.pure (context := context)
            simp only [Core.Pure] at firstPure
            simp [Core.Pure, Phrase.admitted, (Bool.and_eq_true_iff.mp total).1,
              (Bool.and_eq_true_iff.mp total).2, firstPure]⟩
      | none, some second =>
          some ⟨fun {context} => ch% inr second.value, fun {context} => by
            have secondPure := second.pure (context := context)
            simp only [Core.Pure] at secondPure
            simp [Core.Pure, Phrase.admitted, (Bool.and_eq_true_iff.mp total).1,
              (Bool.and_eq_true_iff.mp total).2, secondPure]⟩
      | none, none => none
    else none
  arrow _ _ _ _ := none
  tensor _ _ _ := none
  thunk _ _ _ := none
  data children fields sort _ :=
    if total : (Ty.data children fields sort).total = true then
      (layer (Ty.layer children fields sort)).map fun point =>
        ⟨fun {context} => Phrase.roll point.value, fun {context} => by
          have pure := point.pure (context := context)
          simp only [Core.Pure] at pure
          simp [Core.Pure, Phrase.admitted, total, pure]⟩
    else none
  fieldsNil := ()
  fieldsCons _ _ _ _ := ()
  listNil := ()
  listCons _ _ _ _ := ()

def _root_.RePPL.Inference.Exact.Enumerate.Discrete.Point.inferWithin :
    Nat → (ty : Ty) → Option (Exact.Enumerate.Discrete.Point ty)
  | 0, _ => none
  | layers + 1, ty =>
      TyFold.Lazy.walk
        (Exact.Enumerate.Discrete.Point.inferAlgebra
          (Exact.Enumerate.Discrete.Point.inferWithin layers)) ty

def _root_.RePPL.Inference.Exact.Enumerate.Discrete.Point.infer (ty : Ty) :
    Option (Exact.Enumerate.Discrete.Point ty) :=
  Exact.Enumerate.Discrete.Point.inferWithin 8 ty

end Point

end RePPL.Inference.Enumerate

namespace RePPL.Inference.Exact.Sampling.RuntimeRows

open _root_.RePPL.Ch _root_.RePPL.Ch.Syntax.Core _root_.RePPL.Ch.Syntax.Type.Fold _root_.RePPL.Ch.Syntax.Type _root_.RePPL.Ch.Carrier.Base _root_.RePPL.Ch.Syntax _root_.RePPL.Ch.Carrier.Space _root_.RePPL.Inference.Exact.Encoded

open Exact.Blocks.ExactBlock Probability.Measure

variable {α : Type} {parameters : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {ty : Ty} {grade : Grade} {block : Code context grade ty}
  {code : Val context (Enumerate.Walk.Accum Enumerate.ListOps.listCarrier ty)}
  {encoding : Encoding parameters environment}

/-- Turns a proved row-list emission into the certificate consumed by the
runtime exact-block sampler. `emits` certifies that pure enumeration code
represents the source measure with multiplicity. `result` supplies a
first-order measurable carrier, and `point` supplies a pure fallback outcome.
The constructed preparation code starts the emission at weight one and an
empty table, then records each row's remaining total. Its realization proof
identifies that code with the prepared list at every encoded parameter, and
its table law identifies the original rows with the source kernel. No
positive-total or fixed-table-length assumption is required. -/
@[trust_claim] noncomputable def _root_.RePPL.Inference.Exact.Enumerate.Walk.Emits.runtimeCertificate
    (result : FirstOrder ty) (point : Enumerate.Discrete.Point ty)
    (emits : Enumerate.Walk.Emits Enumerate.ListOps.listCarrier block code) :
    RuntimeTable.Certificate environment result block encoding where
  preparation :=
    let pure := RuntimeTable.prepareCode_pure result.total
      (Enumerate.Walk.startCode_pure Enumerate.ListOps.listCarrier result.total emits.pure)
    ⟨RuntimeTable.prepareCode (Enumerate.Walk.startCode Enumerate.ListOps.listCarrier code), pure,
      Meaning.Measurable.Evidence.valueMeasurable _ _ _ pure⟩
  fallback :=
    ⟨point.value, point.pure, Meaning.Measurable.Evidence.valueMeasurable _ _ _ point.pure⟩
  enumerate parameter := Surface.Derived.ListLaw.denoteDecode base _
    ((Enumerate.Walk.startCode Enumerate.ListOps.listCarrier code).eval base
      (Enumerate.Walk.startCode_pure Enumerate.ListOps.listCarrier result.total emits.pure)
      (encoding.encode parameter))
  realizes parameter := RuntimeTable.prepareCode_eval result.total
    (Enumerate.Walk.startCode_pure Enumerate.ListOps.listCarrier result.total emits.pure)
    (encoding.encode parameter)
  sourceMeaning := ⟨(emits.sound environment result).elim fun meaning _ => meaning.safe⟩
  tableLaw parameter := by
    obtain ⟨_, law⟩ := emits.sound environment result
    exact (Enumerate.Walk.measure_start Enumerate.ListOps.listCarrier result.total emits.pure _
        (law _)).symm.trans
      (congrArg (RuntimeTable.measure result.space) (Enumerate.ListOps.listRead_eq _))

@[trust_claim] noncomputable def sampler (result : FirstOrder ty)
    (point : Enumerate.Discrete.Point ty)
    (emits : Enumerate.Walk.Emits Enumerate.ListOps.listCarrier block code) :
    Encoded.NormalizedAnswer parameters environment block encoding :=
  Blocks.RuntimeBlock.runtimeSampler (emits.runtimeCertificate result point)

/-- Lift a proved row-list emission over a first-order context to an
every-environment runtime table certificate. -/
@[trust_claim] noncomputable def _root_.RePPL.Inference.Exact.Enumerate.Walk.Emits.runtimeCertificateAt
    {context : Ctx} {ty : Ty} {grade : Grade} {block : Code context grade ty}
    {code : Val context (Enumerate.Walk.Accum Enumerate.ListOps.listCarrier ty)}
    (result : FirstOrder ty) (point : Enumerate.Discrete.Point ty)
    (emits : Enumerate.Walk.Emits Enumerate.ListOps.listCarrier block code)
    (inputs : FirstOrderContext context := by first_order_context) :
    RuntimeTable.CertificateAt result block :=
  (emits.runtimeCertificate (environment := inputs) (encoding := Encoding.closed inputs)
    result point).toCertificateAt

end RePPL.Inference.Exact.Sampling.RuntimeRows

namespace RePPL.Inference.Enumerate

open _root_.RePPL.Ch _root_.RePPL.Ch.Syntax.Core _root_.RePPL.Ch.Syntax.Type.Fold _root_.RePPL.Ch.Syntax.Type _root_.RePPL.Ch.Carrier.Base _root_.RePPL.Ch.Syntax _root_.RePPL.Ch.Carrier.Space _root_.RePPL.Inference.Exact.Encoded

end RePPL.Inference.Enumerate
