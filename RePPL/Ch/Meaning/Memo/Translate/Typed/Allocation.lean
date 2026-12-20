module

public import RePPL.Ch.Meaning.Memo.Translate.Typed.Sound
meta import Trust.Claim

public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo.Translate.Typed.Model

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Space.Types

variable {carried : Carried} {base : Ctx} (model : Model carried base)
  (admitted : ∀ input, model.admits input)
  (normalized : ∀ input store, Measure.Measure.IsProbability (model.realize input store).val)
  {draw : Code base .prob carried.table} {initial : Val base carried.store}
  (drawSafe : Safe draw Measure.Set.univ) (initialSafe : Safe initial Measure.Set.univ)
  (realizes : ∀ input, model.realize input (Safe.Meaning.meaning initial initialSafe input) =
    Space.Monad.Laws.embed .prob (Sound.TableSpace carried) (Safe.Meaning.meaning draw drawSafe input))
  {grade : Grade} {ty : Ty}
  {rest : Code (carried.table :: base) grade ty}
  {out : Code (carried.store :: base) grade (.product ty carried.store)}
  (restSafe : Safe rest Measure.Set.univ) (outSafe : Safe out Measure.Set.univ)
  (simulation : CodeSimulation model .here .reads (Latent.fill .pure ty)
    (Latent.passing_fill_pure carried.store ty) rest out)

include admitted normalized realizes simulation restSafe outSafe

theorem allocation_embed (safe : Safe (Phrase.bind draw rest) Measure.Set.univ)
    (input : (environment base).Carrier) :
    Space.Monad.Laws.embed grade (space ty)
        (Safe.Meaning.meaning (projectFrom initial out) (Sound.projectFrom_safe initialSafe outSafe) input) =
      Space.Monad.Laws.embed grade (space ty)
        (Safe.Meaning.meaning (Phrase.bind draw rest) safe input) := by
  let start := Safe.Meaning.meaning initial initialSafe input
  let family : Hom (Sound.TableSpace carried) (environment (carried.table :: base)) :=
    Space.pair (Hom.identity _) (Hom.constant _ _ input)
  let source : Hom (Sound.TableSpace carried) (SFinite.object (space ty)) :=
    Hom.comp (Space.Monad.Laws.embed grade _) (Hom.comp (Safe.Meaning.meaning rest restSafe) family)
  let target : Hom (Sound.StoreSpace carried.store) (SFinite.object (space (.product ty carried.store))) :=
    Hom.comp (Space.Monad.Laws.embed grade _) (Execution.codeAt .reads out outSafe input)
  have typedSquare : Simulate.Square Simulate.Observation.equal (model.realize input) (model.world input)
      (V carried (model.realize input) (model.world input) (Latent.fill .pure ty)
        (Latent.passing_fill_pure carried.store ty)) source target start := by
    intro observed k k' resumes
    have runs := simulation restSafe outSafe input (admitted _) start family rfl (Observed := observed)
    rw [Sound.lowered_here] at runs
    exact runs k k' resumes
  have square : Simulate.Square Simulate.Observation.equal (model.realize input) (model.world input)
      (Simulate.Realizes (Space.first (space ty) (Sound.TableSpace carried))) source target start :=
    Simulate.Square.mono (fun value value' store related =>
      (V.pure (carried := carried) (model.realize input) (model.world input)
        (ty := ty) value value' store).mp related) typedSquare
  have run := Simulate.Square.law (normalized input) square
  rw [realizes] at run
  refine (Sound.projectFrom_embed initialSafe outSafe _ input).trans (run.symm.trans ?_)
  exact (Safe.Meaning.bind_embed_everywhere draw rest safe drawSafe restSafe input).symm

@[trust_claim] theorem allocation_lawRefines :
    Rewrite.LawRefines (Phrase.bind draw rest) (projectFrom initial out) := by
  intro region safe
  have everywhere := Safe.bind drawSafe restSafe
  have projected := Sound.projectFrom_safe initialSafe outSafe
  refine ⟨Safe.safe_restrict _ (fun _ _ => trivial) projected, Hom.ext fun point => ?_⟩
  rw [Safe.Meaning.meaningOn_eq_meaning _ projected, Safe.Meaning.meaningOn_eq_meaning _ everywhere]
  exact Space.Monad.Laws.embed_injective _ _
    (allocation_embed model admitted normalized drawSafe initialSafe realizes restSafe outSafe simulation
      everywhere point.val)

end RePPL.Ch.Meaning.Memo.Translate.Typed.Model
