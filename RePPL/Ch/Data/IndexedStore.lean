module

public import RePPL.Ch.Meaning.Fold.TabulateM
public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Meaning.Safe.TacticAttr
meta import RePPL.Ch.Meaning.Safe.TacticAttr
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Data

open Probability Probability.QuasiBorel Syntax.Core Syntax.Type Syntax.Binding
open Meaning Meaning.Space.Types Meaning.Safe.Meaning

structure IndexedStore (shape : Shape) (value : Ty) where
  Store : Ty
  empty : Val [] Store
  read : Val [.index shape, Store] (.sum .unit value)
  put : Val [value, .index shape, Store] Store
  emptySafe : Safe empty Measure.Set.univ
  readSafe : Safe read Measure.Set.univ
  putSafe : Safe put Measure.Set.univ
  readEmpty : ∀ i, meaning read readSafe (i, meaning empty emptySafe (), ()) = .inl ()
  readPut : ∀ s i v j,
    meaning read readSafe (j, meaning put putSafe (v, i, s, ()), ()) =
      cond (Shape.indexEqual shape j i) (.inr v) (meaning read readSafe (j, s, ()))

namespace IndexedStore

variable {shape : Shape} {value : Ty} (ops : IndexedStore shape value)

abbrev Cells (shape : Shape) (value : Ty) := Ty.tensor shape (.sum .unit value)

noncomputable def view : Hom (space ops.Store) (space (Cells shape value)) :=
  Hom.comp (meaning (.tabulate ops.read) (Safe.tabulate ops.readSafe))
    (Space.pair (Hom.identity _) (Space.terminate _))

theorem view_apply (s : (space ops.Store).Carrier) (i : Shape.Index shape) :
    ops.view s i = meaning ops.read ops.readSafe (i, s, ()) :=
  Safe.Values.tabulate_apply ops.read _ ops.readSafe (s, ()) i

@[trust_claim] theorem view_empty :
    ops.view (meaning ops.empty ops.emptySafe ()) = Hom.constant (space (.index shape)) (space (.sum .unit value)) (.inl ()) :=
  Hom.ext fun i => (ops.view_apply _ i).trans (ops.readEmpty i)

@[trust_claim] theorem view_put (s : (space ops.Store).Carrier)
    (i : Shape.Index shape) (v : (space value).Carrier) :
    ops.view (meaning ops.put ops.putSafe (v, i, s, ())) =
      Fold.TabulateM.written (ops.view s) i (.inr v) := by
  refine Hom.ext fun j => ?_
  erw [view_apply, ops.readPut, Fold.TabulateM.written_apply, view_apply]

def initial {context : Ctx} : Val context ops.Store :=
  ops.empty.rename Renaming.empty

@[safe_rule] theorem initial_safe {context : Ctx} : Safe (ops.initial (context := context)) Measure.Set.univ :=
  Safe.rename _ _ ops.emptySafe

theorem initial_apply {context : Ctx} (input : (environment context).Carrier) :
    meaning (ops.initial (context := context)) ops.initial_safe input = meaning ops.empty ops.emptySafe () :=
  Safe.Meaning.rename_at ops.empty ops.emptySafe Renaming.empty ops.initial_safe input () (fun bound => nomatch bound)

end IndexedStore
end RePPL.Ch.Data
