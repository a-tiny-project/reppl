module

public import RePPL.Choir.Law.Symbolic.Run.DataChain
public import RePPL.Choir.Law.Symbolic.Run.Control

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law.Symbolic.Run.DataChain.CPS

open RePPL.Ch RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.Space.Types Probability.QuasiBorel

theorem dataChain_simulates_cps_bind {α β : Type} {target : Space SFinite.realSource}
    {related : α → target.Carrier → Prop} (run : RegionRunner) {slots : Law.Slots}
    {store : Semantics.Symbolic.Value.Store} {next : Nat}
    {point : (environment (Law.context slots)).Carrier}
    (agrees : Table.Store.StoresAgree slots store.reify point) {operands : List Nat} {result : Ty}
    {attributes : List (String × Dialect.Attr)} {regions : List Dialect.Region}
    (each : ∀ chosen,
      chosen ∈ regions →
        ∀ later,
          next + 1 ≤ later →
            ∀ argument answer stored semantic
              (law : Hom (environment (argument :: Law.context slots)) (laws .sfin (space answer))),
              Law.regionLaw .sfin slots later chosen argument answer = some law →
                (∀ sample, Symbolic.Agrees sample argument stored semantic) →
                Table.Product.PartialObserves
                  (fun value point => ∀ sample, Symbolic.Agrees sample answer value point)
                  (run later chosen ⟨argument, stored⟩ answer) (law (semantic, point)))
    {law : Hom (environment (Law.context slots)) (laws .sfin (space result))}
    (sourceLaw : Law.opLaw .sfin slots next (.mk .dataChain operands result attributes regions) =
      some law)
    (restRunner : Semantics.Symbolic.Value.Entry → Option (Exact.Table β))
    (consume : β → Option (Exact.Table α)) (kernel : Hom (space result) (SFinite.object target))
    (eachReturn : ∀ entry semantic,
      (∃ value,
          entry = (⟨result, value⟩ : Semantics.Symbolic.Value.Entry) ∧
            ∀ sample, Symbolic.Agrees sample result value semantic) →
        Table.Product.PartialObserves related
          (Exact.Table.Algebra.tableBind (restRunner entry) consume) (kernel semantic)) :
    Table.Product.PartialObserves related
      (Exact.Table.Algebra.tableBind
        (dataChainRunCPS run store next (.mk .dataChain operands result attributes regions) regions
          restRunner)
        consume)
      (SFinite.bind (law point) kernel) := by
  have observed := dataChain_simulates_cps run agrees each sourceLaw
    (fun entry => Exact.Table.Algebra.tableBind (restRunner entry) consume) kernel eachReturn
  unfold dataChainRunCPS at observed ⊢
  cases decodedFound : Semantics.DataChain.decode store.reify
      (.mk .dataChain operands result attributes regions) with
  | none => intro table ran; simp [Exact.Table.Algebra.tableBind] at ran
  | some decoded =>
      simp only [decodedFound, Option.bind_some] at observed ⊢
      cases evaluated : decoded.operation.eval (fun _ => true) (fun _ => true)
        (fun site region argument result =>
          if _member : region ∈ regions then do
            let symbolic ← Semantics.Symbolic.Value.Entry.embed argument
            let measure ← run (next + 1 + decoded.operation.spec.regionOffset site)
              region symbolic result
            Exact.Table.Bind.bindTable? measure fun answer =>
              (Semantics.Symbolic.Convert.reify result answer).map Exact.Table.dirac
          else none) store.reify with
      | none => intro table ran; simp [Exact.Table.Algebra.tableBind] at ran
      | some measure =>
          simp only [evaluated, Option.bind_some] at observed ⊢
          apply Control.observes_partial_bind_assoc (table := some measure)
            (fun answer =>
              (Semantics.Symbolic.Convert.embed decoded.operation.spec.state answer).bind
                fun symbolic => restRunner ⟨decoded.operation.spec.state, symbolic⟩)
            consume
          change Table.Product.PartialObserves related (Exact.Table.Bind.bindTable? measure fun answer =>
            Exact.Table.Algebra.tableBind ((Semantics.Symbolic.Convert.embed decoded.operation.spec.state answer).bind fun symbolic =>
              restRunner ⟨decoded.operation.spec.state, symbolic⟩) consume) _
          have reassociate : (fun answer =>
                Exact.Table.Algebra.tableBind
                  ((Semantics.Symbolic.Convert.embed decoded.operation.spec.state answer).bind
                    fun symbolic => restRunner ⟨decoded.operation.spec.state, symbolic⟩)
                  consume) =
              (fun answer =>
                (Semantics.Symbolic.Convert.embed decoded.operation.spec.state answer).bind
                  fun symbolic =>
                    Exact.Table.Algebra.tableBind
                      (restRunner ⟨decoded.operation.spec.state, symbolic⟩) consume) := by
            funext answer
            cases embedded : Semantics.Symbolic.Convert.embed decoded.operation.spec.state answer <;>
              rfl
          rw [reassociate]
          exact observed

end RePPL.Choir.Law.Symbolic.Run.DataChain.CPS
