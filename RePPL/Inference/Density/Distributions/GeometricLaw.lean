module

public import RePPL.Distributions.Geometric.Kernel
import RePPL.Inference.Density.Registry
meta import RePPL.Inference.Density.Registry

@[expose] public section

/-! The geometric source's Church registrations live here. Its safety and
kernel readings live in `Geometric.Kernel`, independently of the registry. -/

namespace RePPL.Inference.Density.Distributions.GeometricLaw

open RePPL.Distributions.Geometric

attribute [church] Kernel.call_safe Kernel.call_kernel_precomp

end RePPL.Inference.Density.Distributions.GeometricLaw
