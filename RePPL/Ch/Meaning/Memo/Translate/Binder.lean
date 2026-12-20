module

public import RePPL.Ch.Meaning.Memo.Translate.Values

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo.Translate

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Syntax.Binding

inductive Binder {carried : Carried} {base source target : Ctx} (hole : Hole carried base source target) :
    {bound passed : Ty} → (latent : Latent Effect bound) →
      Latent.passing carried.store latent = passed → Type
  | stable (bound : Ty) : Binder hole (Latent.fill .pure bound) (Latent.passing_fill_pure carried.store bound)
  | reading {bound passed : Ty} (latent : Latent Effect bound)
      (mapped : Latent.passing carried.store latent = passed) : Binder hole latent mapped

namespace Binder

variable {carried : Carried} {base source target : Ctx} {hole : Hole carried base source target}

def extended : {bound passed : Ty} → {latent : Latent Effect bound} →
    {mapped : Latent.passing carried.store latent = passed} → Binder hole latent mapped →
      Hole carried base (bound :: source) (passed :: target)
  | _, _, _, _, .stable bound => .there bound hole
  | _, _, _, _, .reading latent mapped => .reading latent mapped hole

theorem related
    (actualM : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store))
    {bound passed : Ty} {latent : Latent Effect bound}
    {mapped : Latent.passing carried.store latent = passed} (binder : Binder hole latent mapped)
    {store : (Sound.StoreSpace carried.store).Carrier}
    {input : (Space.Types.environment target).Carrier}
    {family : Hom (Sound.TableSpace carried) (Space.Types.environment source)}
    {value : Hom (Sound.TableSpace carried) (Space.Types.space bound)}
    {value' : (Space.Types.space passed).Carrier}
    (head : V carried actualM world latent mapped value value' store)
    (tail : Related (V carried actualM world) hole store input family) :
    Related (V carried actualM world) binder.extended store (value', input) (Space.pair value family) := by
  cases binder with
  | stable =>
      have same := (V.pure actualM world value value' store).mp head
      rw [same]
      exact Related.there value' tail
  | reading latent mapped => exact Related.reading head tail

theorem lowered {bound passed : Ty} {latent : Latent Effect bound}
    {mapped : Latent.passing carried.store latent = passed} (binder : Binder hole latent mapped)
    (value : (Space.Types.space passed).Carrier) (input : (Space.Types.environment target).Carrier) :
    Sound.lowered binder.extended (value, input) = Sound.lowered hole input := by
  cases binder with
  | stable => exact Sound.lowered_there hole bound value input
  | reading latent mapped => exact Sound.lowered_reading hole latent mapped value input

end Binder

end RePPL.Ch.Meaning.Memo.Translate
