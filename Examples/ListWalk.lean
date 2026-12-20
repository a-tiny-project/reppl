module

public import RePPL.Distributions.Prelude.Uniform
public import RePPL.Inference.Derive.Command
import RePPL.Choir.Deliver
meta import RePPL.Distributions.Prelude.Uniform


set_option reppl.derive.production true

@[expose] public section

namespace Examples.ListWalk

open RePPL.Ch RePPL.Inference.Core.Agreement RePPL.Inference.Core.Answer RePPL.Inference.Core RePPL.Inference.Core.Explain RePPL.Inference.Core.Guarantee RePPL.Inference.Core.Law RePPL.Inference.Core.Request RePPL.Inference.Core.RequestMetadata RePPL.Inference.Core.RequestMetadata.State RePPL.Inference.Core.Rules RePPL.Inference.Core.Tactic.LoadFault RePPL.Inference.Derive RePPL.Inference.Derive.Continuous RePPL.Inference.Core.Tactic.Decision RePPL.Inference.Derive.Density RePPL.Inference.Derive.Jacobian RePPL.Inference.Derive.Laws RePPL.Inference.Derive.Reexhibit RePPL.Inference.Derive.Refute RePPL.Inference.Derive.Refute.Point RePPL.Inference.Derive.Request RePPL.Inference.Core.Tactic.SiteFold RePPL.Inference.Derive.Cut RePPL.Inference.Derive.Trace RePPL.Inference.Derive.Trace.Evidence RePPL.Inference.Derive.Trace.Runs RePPL.Inference.Exact.Plan RePPL.Choir.Deliver
open RePPL.Distributions

ch def foldThree ⊢ Prob ℝ := do
  let x ← Prelude.Uniform.uniform 0 1
  return foldr (fun (u : Unit) => fun (s : ℝ) => s + 1) x [(), (), ()]

request foldThreeSampler : ExactSampler foldThree := derive
#deliver foldThreeProgram : ⊢ Prob ℝ := foldThreeSampler.exhibit

ch def fall {n : Nat} (w : ((ℝ × ℝ) × (ℝ × ℝ))^[n]) ⊢ ((ℝ × ℝ) × (ℝ × ℝ))^[n] :=
  tabulate fun (i : Fin [n]) =>
    let b := w[i]
    let vy := b.2.2 + (1/60) * 10
    let y := b.1.2 + (1/60) * vy
    if 500 < y then ((b.1.1, 500), (b.2.1, -(vy * (1/10))))
    else ((b.1.1 + (1/60) * b.2.1, y), (b.2.1, vy))

ch def fallTen {n : Nat} (w : ((ℝ × ℝ) × (ℝ × ℝ))^[n]) ⊢ ((ℝ × ℝ) × (ℝ × ℝ))^[n] :=
  foldr (fun (u : Unit) => fun (s : ((ℝ × ℝ) × (ℝ × ℝ))^[n]) => fall s) w
    [(), (), (), (), (), (), (), (), (), ()]

ch def fallHundred {n : Nat} (w : ((ℝ × ℝ) × (ℝ × ℝ))^[n]) ⊢ ((ℝ × ℝ) × (ℝ × ℝ))^[n] :=
  foldr (fun (u : Unit) => fun (s : ((ℝ × ℝ) × (ℝ × ℝ))^[n]) => fallTen s) w
    [(), (), (), (), (), (), (), (), (), ()]

ch def fallThousand {n : Nat} (w : ((ℝ × ℝ) × (ℝ × ℝ))^[n]) ⊢ ((ℝ × ℝ) × (ℝ × ℝ))^[n] :=
  foldr (fun (u : Unit) => fun (s : ((ℝ × ℝ) × (ℝ × ℝ))^[n]) => fallHundred s) w
    [(), (), (), (), (), (), (), (), (), ()]

ch def walk ⊢ Prob (ℝ × ℝ) := do
  let a ← Prelude.Uniform.uniform 0 6
  let w := (tabulate fun (i : Fin [2]) => ((100 * cos a, 400 * sin a), (sin a, 0)) :
    ((ℝ × ℝ) × (ℝ × ℝ))^[2])
  let final := fallThousand w
  return ((final[0]).1.1, (final[1]).2.2)

request walkSampler : ExactSampler walk := derive
#deliver walkProgram : ⊢ Prob (ℝ × ℝ) := walkSampler.exhibit

end Examples.ListWalk
