module

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Exact.Forms.MonteCarlo

@[expose] public section

/-! A step that keeps part of the state, and a move of the rest, as Church code.

`Code.keepBlock keep blockStep` reads `keep` of the current state, draws a
block from `blockStep` at the kept part, and returns both.
`Code.blockMove move` runs `move` at a pair's block with its kept part
beneath, and returns the kept part with the moved block. A move that keeps
the block step's law at every kept value keeps the keep-block step's law
from every start: first-order in Inference/SMC/Block.lean, at the law in
Inference/Requests/Population/Block.lean.
-/

set_option autoImplicit false

namespace RePPL.Ch

/-- Read a phrase over the kept part beneath the state it was kept from. The
kept part stays at the head, and the state below it is skipped. -/
def Syntax.Binding.Renaming.keepUnder {context : Core.Ctx} {current rest : Type.Ty} :
    Renaming (rest :: context) (rest :: current :: context) :=
  Renaming.lift (Renaming.weaken current)

/-- Read a phrase over the block and the kept part beneath the pair they were
read from. -/
def Syntax.Binding.Renaming.blockUnder {context : Core.Ctx} {rest block : Type.Ty} :
    Renaming (block :: rest :: context) (block :: rest :: Type.Ty.product rest block :: context) :=
  Renaming.lift (Renaming.lift (Renaming.weaken (Type.Ty.product rest block)))

/-- A step that keeps part of the state: read `keep` of the current state, draw
the block from `blockStep` at the kept part, and return the kept part with the
block. -/
def Syntax.Core.Code.keepBlock {context : Ctx} {current rest block : Type.Ty}
    (keep : (context, current) ⊢ rest) (blockStep : (context, rest) ⊢ Measure block) :
    (context, current) ⊢ Measure (rest × block) :=
  ch% do
    let kept ← pure keep
    let value ← blockStep.rename Binding.Renaming.keepUnder
    pure (kept, value)

/-- A move of the block with the kept part fixed: read the kept part and the
block, run `move` at the block with the kept part beneath it, and return the
kept part with the moved block. -/
def Syntax.Core.Code.blockMove {context : Ctx} {rest block : Type.Ty}
    (move : (context, rest, block) ⊢ Prob block) : (context, rest × block) ⊢ Prob (rest × block) :=
  ch% state ⊢ do
    let kept ← pure state.1
    let oldBlock ← pure state.2
    let moved ← move.rename Binding.Renaming.blockUnder
    pure (kept, moved)

/-- A weighted sampler for the keep-block step: read `keep` of the current
state, draw a weighted block from `sampler` at the kept part, and return the
kept part with the block, keeping the weight. -/
def Syntax.Core.Code.keepBlockSampler {context : Ctx} {current rest block : Type.Ty}
    (keep : (context, current) ⊢ rest) (sampler : (context, rest) ⊢ Prob (block × ℝ≥0)) :
    (context, current) ⊢ Prob ((rest × block) × ℝ≥0) :=
  ch% do
    let kept ← pure keep
    let weighted ← sampler.rename Binding.Renaming.keepUnder
    pure ((kept, weighted.1), weighted.2)

end RePPL.Ch
