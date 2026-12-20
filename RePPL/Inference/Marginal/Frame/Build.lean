module

public import RePPL.Inference.Marginal.Frame

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Probability

variable {Γ Δ : Ctx} {A : Ty}

def Frame.shared (base : Suffix Γ Δ) : Frame Δ Γ :=
  ⟨[], .nil, .same base⟩

def Frame.latent (b : Frame Δ Γ) (cell : Cell Δ b.latents A) : Frame Δ (A :: Γ) :=
  ⟨A :: b.latents, .cons cell b.cells, .cons (.var .head) (b.reads.grow A)⟩

def Frame.read (b : Frame Δ Γ) (value : Val Γ A) : Frame Δ (A :: Γ) :=
  ⟨b.latents, b.cells, .cons (value.subst b.reads.subst) b.reads⟩

def Frame.carry (b : Frame Δ Γ) (value : Val Δ A) : Frame Δ (A :: Γ) :=
  ⟨b.latents, b.cells, .cons (value.rename (inBack b.latents)) b.reads⟩

end RePPL.Inference.Marginal.Frame
