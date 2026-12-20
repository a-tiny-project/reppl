module

public import RePPL.Ch.Meaning.Memo.Translate.Typed.Allocation
public import RePPL.Ch.Meaning.Memo.Translate.ReadFamily
public import RePPL.Ch.Syntax.FirstOrderDecision

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo.Translate.Typed.Closed

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Syntax.Binding FirstOrder.MemoCache

attribute [local instance low] Classical.propDecidable

variable {keyTy result : Ty} {base : Ctx} (keyed : Key keyTy)
  (firstOrder : Syntax.FirstOrder result) {body : Code (keyTy :: base) .prob result}
  (bodySafe : Safe body Measure.Set.univ)

/-- The memo table's model: the table law overlaid by the store, and stores
growing by extension. -/
noncomputable def model : Model (Carried.memo keyTy result) base where
  realize environment := Sound.overlayLaw keyed (Sound.tableLaw keyed firstOrder body bodySafe environment)
  world _ := Sound.storeWorld
  admits _ := True

/-- The memo read: a hit returns the held value, a miss draws the body and
appends the entry. -/
abbrev reader (body : Code (keyTy :: base) .prob result) : Reader (Carried.memo keyTy result) base :=
  readCodeWith keyed body .append

theorem readsWith (insertion : Insertion) :
    Reads (model keyed firstOrder bodySafe) (readCodeWith keyed body insertion) := by
  intro source target hole key key' found keySafe keySafe' safe outSafe input _ store family related
    Observed continuation continuation' resumes
  exact ReadFamily.related_value keyed firstOrder body bodySafe _ found keySafe keySafe' safe input family store
    related insertion continuation continuation' resumes

theorem reads : Reads (model keyed firstOrder bodySafe) (reader keyed body) :=
  readsWith keyed firstOrder bodySafe .append

include firstOrder in
/-- The memo table's model realizes every store as a probability law: the table
law overlaid by it. -/
theorem normalized : ∀ environment store,
    Measure.Measure.IsProbability ((model keyed firstOrder bodySafe).realize environment store).val :=
  fun environment store => by
    show Measure.Measure.IsProbability (Sound.overlayLaw keyed _ store).val
    rw [Sound.overlayLaw_apply]
    apply SFinite.bind_probability
    · show Measure.Measure.IsProbability (Sound.tableLaw keyed firstOrder body bodySafe environment).val
      rw [Sound.tableLaw_apply]
      exact SFinite.ofProbability_probability _
    · intro table
      exact SFinite.pure_probability _ _

include firstOrder in
theorem totalWith (insertion : Insertion) :
    Total (readCodeWith keyed body insertion) (Safe body Measure.Set.univ) := fun bodySafe =>
  ⟨model keyed firstOrder bodySafe, readsWith keyed firstOrder bodySafe insertion, fun _ => True.intro,
    normalized keyed firstOrder bodySafe⟩

include firstOrder in
/-- The memo table's reader is total: its model admits every environment, and
realizes every store as a probability law. -/
theorem total : Total (reader keyed body) (Safe body Measure.Set.univ) :=
  totalWith keyed firstOrder .append

/-- The memo table's reader is total at a result the decision finds first-order. -/
theorem total_of {insertion : Insertion} (found : (Syntax.FirstOrderDecision.firstOrder? result).isSome = true) :
    Total (readCodeWith keyed body insertion) (Safe body Measure.Set.univ) :=
  totalWith keyed (Option.get _ found).down insertion

theorem realize_probability {source target : Ctx} (hole : Hole (Carried.memo keyTy result) base source target)
    (input : (Space.Types.environment target).Carrier) (store : (Sound.StoreSpace (Store keyTy result)).Carrier) :
    Measure.Measure.IsProbability (Sound.realize keyed firstOrder body bodySafe hole input store).val :=
  normalized keyed firstOrder bodySafe (Sound.lowered hole input) store

theorem realize_nil (input : (Space.Types.environment base).Carrier) :
    (model keyed firstOrder bodySafe).realize input (FirstOrder.List.encode (element := .product keyTy result) []) =
      Sound.tableLaw keyed firstOrder body bodySafe input := by
  change Sound.overlayLaw keyed _ _ = _
  rw [Sound.overlayLaw_apply]
  have overlay : Sound.overlaid keyed
      (Hom.constant (Sound.TableSpace (Carried.memo keyTy result)) _ (FirstOrder.List.encode (element := .product keyTy result) []))
      (Hom.identity (Sound.TableSpace (Carried.memo keyTy result))) = Hom.identity _ := by
    refine Hom.ext fun table => ?_
    rw [Sound.overlaid_apply]
    unfold Sound.entries
    change Cache.Keyed.overlay keyed (FirstOrder.List.decode (element := .product keyTy result)
      (FirstOrder.List.encode (element := .product keyTy result) [])) table = table
    rw [FirstOrder.List.decode_encode, Cache.Keyed.overlay_nil keyed]
  rw [overlay]
  exact SFinite.bind_unit _

theorem realize_empty (input : (Space.Types.environment base).Carrier) :
    Sound.realize keyed firstOrder body bodySafe (Hole.here : Hole (Carried.memo keyTy result) base (Table keyTy result :: base) base) input
        (FirstOrder.List.encode (element := .product keyTy result) []) =
      Sound.tableLaw keyed firstOrder body bodySafe input := by
  unfold Sound.realize
  rw [Sound.lowered_here]
  exact realize_nil keyed firstOrder bodySafe input

private theorem initial (input : (Space.Types.environment base).Carrier) :
    (model keyed firstOrder bodySafe).realize input
        (Safe.Meaning.meaning (Phrase.listNil : Val base (Store keyTy result)) Safe.listNil input) =
      Sound.tableLaw keyed firstOrder body bodySafe input := by
  rw [Safe.Rules.listNil_apply, realize_nil]

theorem allocation_embed {grade : Grade} {ty : Ty}
    {rest : Code (Table keyTy result :: base) grade ty}
    {out : Code (Store keyTy result :: base) grade (.product ty (Store keyTy result))}
    (restSafe : Safe rest Measure.Set.univ) (outSafe : Safe out Measure.Set.univ)
    (simulation : CodeSimulation (model keyed firstOrder bodySafe)
      (Hole.here : Hole (Carried.memo keyTy result) base (Table keyTy result :: base) base) .reads (Latent.fill .pure ty)
      (Latent.passing_fill_pure (Store keyTy result) ty) rest out)
    (safe : Safe (Phrase.bind (Code.mem keyed body) rest) Measure.Set.univ)
    (input : (Space.Types.environment base).Carrier) :
    (Space.Monad.Laws.embed grade (Space.Types.space ty)).toFun
        (Safe.Meaning.meaning (project out) (Sound.project_safe outSafe) input) =
      (Space.Monad.Laws.embed grade (Space.Types.space ty)).toFun
        (Safe.Meaning.meaning (Phrase.bind (Code.mem keyed body) rest) safe input) :=
  Model.allocation_embed (model keyed firstOrder bodySafe) (fun _ => trivial) (normalized keyed firstOrder bodySafe)
    (Safe.mem_firstOrder keyed bodySafe firstOrder) Safe.listNil (initial keyed firstOrder bodySafe)
    restSafe outSafe simulation safe input

theorem allocation_lawRefines {grade : Grade} {ty : Ty}
    {rest : Code (Table keyTy result :: base) grade ty}
    {out : Code (Store keyTy result :: base) grade (.product ty (Store keyTy result))}
    (restSafe : Safe rest Measure.Set.univ) (outSafe : Safe out Measure.Set.univ)
    (simulation : CodeSimulation (model keyed firstOrder bodySafe)
      (Hole.here : Hole (Carried.memo keyTy result) base (Table keyTy result :: base) base) .reads (Latent.fill .pure ty)
      (Latent.passing_fill_pure (Store keyTy result) ty) rest out) :
    Rewrite.LawRefines (Phrase.bind (Code.mem keyed body) rest) (project out) :=
  Model.allocation_lawRefines (model keyed firstOrder bodySafe) (fun _ => trivial) (normalized keyed firstOrder bodySafe)
    (Safe.mem_firstOrder keyed bodySafe firstOrder) Safe.listNil (initial keyed firstOrder bodySafe)
    restSafe outSafe simulation

end RePPL.Ch.Meaning.Memo.Translate.Typed.Closed
