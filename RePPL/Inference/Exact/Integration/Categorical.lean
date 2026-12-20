module
import RePPL.Ch.Surface

public import RePPL.Inference.Exact.Integration.Rename
public import RePPL.Distributions.Categorical.Code
meta import Trust.Claim

@[expose] public section

/-! # The categorical code's integrator block

The integrator translation refuses the tensor nodes through which the decoder
beneath the weights reads its draw, so it can't read that code node by node. The
code registers a block instead (`integrationBlock`, registered by `blocks`): the
expectation block of the code beneath the weights, read whole
(`bodyCode_of_tail`). The block reads a renamed body as it reads the body
(`tailCode_rename`).
-/

set_option autoImplicit false

namespace RePPL.Inference.Exact.Integration.Categorical

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Distributions.Categorical
open RePPL.Inference.Exact.Integration.Code (blockCode bodyCode)
open RePPL.Inference.Exact.Integration.Rename (blockCode_rename)
open RePPL.Inference.Exact.Integration.Block (Blocks integratorRenaming integratorRenaming_lift)
open RePPL.Inference.Exact.Integration.Relation (integrator integratorContext)

/-- The block of the code beneath the weights, which are the newest variable:
`λk. thunk (lane ← code; force (k lane))`. -/
def tailCode {context : Ctx} {bound : Ty} {grade : Grade} {result : Ty}
    {body : Phrase (bound :: context) (.code grade result)}
    (tail : RePPL.Distributions.Categorical.Code.Tail body) :
    Phrase (integratorContext (bound :: context)) (.val (integrator (.thunk grade result))) := by
  obtain ⟨count, nonzero, rfl, rfl, rfl, _⟩ := tail
  exact blockCode (@RePPL.Distributions.Categorical.Code.beneath count nonzero _) (ch% lane ⊢ lane)

/-- The block is the same code under every lifted renaming. -/
theorem tailCode_rename {source target : Ctx} (rename : Renaming source target) {bound : Ty}
    {grade : Grade} {result : Ty} {body : Phrase (bound :: source) (.code grade result)}
    (tail : RePPL.Distributions.Categorical.Code.Tail body)
    (tail' : RePPL.Distributions.Categorical.Code.Tail (body.rename (Renaming.lift rename))) :
    tailCode tail' = (tailCode tail).rename (integratorRenaming (Renaming.lift rename)) := by
  obtain ⟨count, nonzero, rfl, rfl, rfl, _⟩ := tail
  obtain ⟨count', nonzero', sameBound, sameGrade, sameResult, _⟩ := tail'
  cases sameResult
  cases sameBound
  cases sameGrade
  simp only [integratorRenaming_lift]
  exact (congrArg (fun law => blockCode law (.var .head))
      (RePPL.Distributions.Categorical.Code.beneath_rename (integratorRenaming rename)).symm).trans
    (blockCode_rename (Renaming.lift (integratorRenaming rename))
      (@RePPL.Distributions.Categorical.Code.beneath count nonzero _)
      (.var .head))

/-- The categorical block, registered with the integrator translation: the code
beneath the weights is read whole, as its expectation block. -/
def integrationBlock : Integration.Block where
  code? body := (RePPL.Distributions.Categorical.Code.tail? body).map tailCode
  rename rename body := by
    show Option.map tailCode (RePPL.Distributions.Categorical.Code.tail? (body.rename (Renaming.lift rename))) =
      Option.map (fun code => code.rename (integratorRenaming (Renaming.lift rename)))
        (Option.map tailCode (RePPL.Distributions.Categorical.Code.tail? body))
    have same := RePPL.Distributions.Categorical.Code.tail?_rename rename body
    cases found : RePPL.Distributions.Categorical.Code.tail? body with
    | none =>
        rw [found] at same
        have missed : RePPL.Distributions.Categorical.Code.tail? (body.rename (Renaming.lift rename)) = none :=
          Option.not_isSome_iff_eq_none.mp fun hit => Bool.false_ne_true (same.symm.trans hit)
        exact (congrArg (Option.map tailCode) missed).trans rfl
    | some tail =>
        rw [found] at same
        obtain ⟨tail', found'⟩ := Option.isSome_iff_exists.mp same
        exact (congrArg (Option.map tailCode) found').trans
          (congrArg some (tailCode_rename rename tail tail'))

/-- The blocks the integrator translation reads bind bodies by. -/
@[instance_reducible] def blocks : Blocks := Blocks.singleton integrationBlock

theorem code?_blocks {context : Ctx} {bound : Ty} {grade : Grade} {result : Ty}
    (body : Phrase (bound :: context) (.code grade result)) :
    @Blocks.code? blocks _ _ _ _ body = (RePPL.Distributions.Categorical.Code.tail? body).map tailCode := by
  show List.findSome? (fun block : Integration.Block => block.code? body) [integrationBlock] = _
  cases found : (RePPL.Distributions.Categorical.Code.tail? body).map tailCode <;>
    simp [List.findSome?, integrationBlock, found]

/-- A bind's body that is the code beneath its weights is read whole, as the
categorical block. -/
theorem bodyCode_of_tail {context : Ctx} {bound : Ty} {grade : Grade} {result : Ty}
    {body : Phrase (bound :: context) (.code grade result)}
    {tail : RePPL.Distributions.Categorical.Code.Tail body}
    (found : RePPL.Distributions.Categorical.Code.tail? body = some tail) (translated) :
    @bodyCode blocks _ _ _ _ body translated = .total (tailCode tail) := by
  letI : Blocks := blocks
  exact Integration.Code.bodyCode_of_block
    ((code?_blocks body).trans (congrArg (Option.map tailCode) found)) translated

end RePPL.Inference.Exact.Integration.Categorical
