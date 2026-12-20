module

public import RePPL.Inference.Marginal.Frame.Leaves
public import RePPL.Inference.Marginal.Frame.Close
public import RePPL.Inference.Marginal.Frame.Case
public import RePPL.Inference.Marginal.Frame.Join
public import RePPL.Inference.Marginal.Frame.Loop
public import RePPL.Inference.Marginal.Frame.Extend
public import RePPL.Inference.Marginal.Frame.ForceAt
public import RePPL.Inference.Marginal.Frame.Store
public import RePPL.Inference.Marginal.Frame.Rooted
public import RePPL.Inference.Marginal.Frame.Through.At
public import RePPL.Inference.Marginal.Frame.TableForce
public import RePPL.Ch.Syntax.Site
public import RePPL.Ch.Syntax.Let
public import RePPL.Inference.Marginal.Marginalize.CellId
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # Derivations: the rules as data, and what a derivation realizes

A `Deriv` is a derivation of the frame judgment built from the proved rules,
one constructor per rule, with the latents labelled by the cells they are.
`Deriv.sound` reads it as the judgment `J`. A planner's output is a `Deriv`.
Its footprint is computed from it, so neither a planner nor a hook supplies
the footprint (`Deriv.footprint`), and strict marginalization is a check on
that footprint (`Deriv.strict`).

**Why the footprint is computed from the derivation.** Which latent a
derivation realizes is not a property of the judgment it proves. Take
`x ← gaussian (0, 1); y ← gaussian (0, 1)` with `x` delayed and `y` not. One
derivation draws `y` in the residual and keeps `x`'s cell. Another draws `x`
and keeps a cell of the same family at the same place for `y`. The residual
programs are equal, and the frames they leave have the same entry, so both
prove the same `J`. A meaning that respects `J` cannot tell them apart. The
derivation can: the constructor that drew a latent names its label.

**Labels.** A label is the cell's site: the position, in object-level child
positions, of the binder whose draw the cell delays (`CellId`). `Deriv`
carries the path of the statement it derives and the site of the binder its
result is bound to, so `defer` labels its cell by a site the derivation's
shape fixes, and nothing chooses a label. Each constructor states how the
labels change: `defer` adds one, `extend` inserts the child's after the
parent's, a force drops the label of the cell it draws, a fronting moves one,
a block's end keeps the labels its thinning selects. A loop names the cells its
invariant carries by the loop's site and their position (`carriedLabels`): its
start and each turn may end at any labels, a turn begins at the carried ones,
and the loop ends at them, so the renaming is fixed by the invariant and no
derivation chooses it.

**What is not a constructor.** A rule between two frames of equal entry, with no
label map it determines, would let a derivation relabel two exchangeable cells
and so falsify its footprint: `Exchange.J.convert`, `Exchange.J.exchange`,
`ForceAt.J.force` at an arbitrary `Frame.Forces` and a free `Store.J.hold` are not
constructors. Their instances with a determined transition are: fronting,
rooting, storing, a block's end, and each force. A block's end is one rule,
`closeOver`, at any bases: it returns a pack, keeps the latents a thinning
selects, and may keep less of each base. Closing a block, rereading at a block's
or a turn's end, carrying a loop's start and turn into its invariant, and an
arm's end at a case whose arms end at one frame are its instances. A join, whose
arms end at frames a tag joins (`join`), is not: the joined frame is defined
where both arms' frames are, which no one arm's closing knows. An arbitrary
adapter (`Close.J.close`) is not a constructor. Two frames that are equal, not
only of equal entry, have the same cells in the same order, so `transport`
replaces the frames before and after by equal ones with the labels unchanged. It
carries the equalities as data, so a frame put in normal form once is handed on
without the kernel checking the two frames definitionally equal when it
evaluates a footprint; `entry` and `exit` are its instances at one end. A force
outside any turn is `forceAtBoundary` at a bound past every source variable
(`forceAt`), so no variable is asked about.

**Sites.** A site is a position in the written program (`RePPL.Ch.Syntax.Site`),
the argument indices `Surface.Sites` counts. `seq`, `lift`, `case`, `join` and
`foldM` extend the path by their children's positions, so a binder's site is
fixed by the derivation's shape. A call is the callee substituted at its
arguments, so a callee's statements are derived where the call stands, and their
sites extend the call's position. -/

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Marginalize.Deriv

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append
open RePPL.Inference.Marginal.CellCode (CellFamily TableStat)
open Leaves Absorb Store Close Case Join Loop Extend TableForce Rooted
open RePPL.Inference.Marginal.Frame.Front
open RePPL.Inference.Marginal.Frame.ForceAt

open RePPL.Ch.Syntax (Site)

/-- What a step realized: a cell drawn whole, or a table's cell at one key. -/
inductive Realized where
  | whole (cell : CellId)
  | atKey (cell : CellId)
  deriving DecidableEq, Repr

/-- A realization and whether it happened at its cell's own boundary. -/
structure Mark where
  realized : Realized
  atBoundary : Bool
  deriving DecidableEq, Repr

/-- How many variables a suffix drops. -/
def dropped {Γ₀ Γ : Ctx} : Suffix Γ₀ Γ → Nat
  | .refl => 0
  | .cons ending => dropped ending + 1

/-- The labels a thinning keeps. -/
def selectLabels {L' L : Ctx} : Thin L' L → List CellId → List CellId
  | .keep kept, label :: labels => label :: selectLabels kept labels
  | .drop kept, _ :: labels => selectLabels kept labels
  | _, _ => []

/-- The position of a variable, from the newest. -/
def depth {L : Ctx} {V : Ty} : Var L V → Nat
  | .head => 0
  | .tail inner => depth inner + 1

/-- The labels with the one at `depth` moved to the front. -/
def frontLabels (labels : List CellId) (depth : Nat) : List CellId :=
  match labels[depth]? with
  | some label => label :: labels.eraseIdx depth
  | none => labels

/-- Whether a source variable older than the `inner` newest reads nothing of
the latent at `index`, read through the frame's reads. -/
def UnreadOutside {Δ Γ L : Ctx} {V : Ty} (reads : Reads Δ L Γ) (index : Var L V) (inner : Nat) : Prop :=
  ∀ {W : Ty} (boundVar : Var Γ W), inner ≤ depth boundVar →
    (PartialRenaming.renameOption (reads.subst boundVar)
      (dropAt (L ++ Δ) (inFront (Δ := Δ) index))).isSome = true

variable {Γ Γ₀ Δ Δ₀ L : Ctx} {A B C C' V W stat obs θ result : Ty} {g h : Grade}

def liftedBinder (path binder : Site) : Site :=
  if path == binder then path ++ [Site.liftInner] else binder

/-- **A derivation** of the frame judgment at a path, the binder its result is
bound to, and labels for the latents before and after. -/
inductive Deriv : Site → Site → {Γ₀ Γ Δ₀ Δ : Ctx} → {A B : Ty} → {g h : Grade} →
    Suffix Γ₀ Γ → Suffix Δ₀ Δ → Frame Δ Γ → Code Γ g A → Code Δ h B →
    Frame (B :: Δ₀) (A :: Γ₀) → List CellId → List CellId → Type where
  | pass {path binder : Site} {Γ Δ : Ctx} {A : Ty} {g : Grade} {b : Frame Δ Γ} {M : Code Γ g A}
      {M' : Code Δ g A} {labels : List CellId}
      (reads : b.translate M = some M') (sourceSafe : Safe M Measure.Set.univ)
      (residualSafe : Safe M' Measure.Set.univ) :
      Deriv path binder .refl .refl b M M' (b.pass A) labels labels
  | alias {path binder : Site} {Γ Δ : Ctx} {A : Ty} {b : Frame Δ Γ} {labels : List CellId}
      (value : Val Γ A) (valueSafe : Safe value Measure.Set.univ) :
      Deriv path binder .refl .refl b (Phrase.ret value) (Phrase.ret .unit) (b.alias value) labels labels
  | defer {path binder : Site} {Γ Δ : Ctx} {A stat : Ty} {g : Grade} {b : Frame Δ Γ} {M : Code Γ g A}
      {D : DrawFamily stat A} {place : Val Δ stat} {labels : List CellId}
      (draws : DrawsAs b M D place (.var .head)) :
      Deriv path binder .refl .refl b M (Phrase.ret place) (b.defer D (.var .head)) labels ({ site := binder } :: labels)
  | extend {path binder : Site} {Γ Δ L : Ctx} {A V θ stat : Ty} {g : Grade} {F : DrawFamily stat V}
      {place : Val Δ stat} {rest : Cells Δ L} {reads : Reads Δ (V :: L) Γ} {M : Code Γ g A}
      {parameter : Val Δ θ} {parent : CellId} {others : List CellId}
      (chain : Chain F θ A)
      (chains : ChainsAs ⟨V :: L, .cons (Cell.root F place) rest, reads⟩ M .head chain.kernel parameter)
      (flips : chain.Flips) :
      Deriv path binder .refl .refl ⟨V :: L, .cons (Cell.root F place) rest, reads⟩ M
        (Phrase.ret (chain.extend.subst (two place parameter)))
        ⟨V :: A :: L,
          .cons ⟨.product chain.condStat A, chain.cond, chain.condStat, .projectSecond (.var .head),
            .pair (.var .head) (.var (.tail .head))⟩
            (.cons (Cell.root chain.root (.projectFirst (.var .head))) (rest.weaken _)),
          .cons (.var (.tail .head)) ((reads.weaken _).insert A)⟩
        (parent :: others) (parent :: { site := binder } :: others)
  | lift {path binder : Site} {Γ₀ Γ Δ₀ Δ : Ctx} {A B : Ty} {h : Grade} {sourceBase : Suffix Γ₀ Γ}
      {residualBase : Suffix Δ₀ Δ} {b : Frame Δ Γ} {M : Code Γ .prob A} {R : Code Δ h B}
      {after : Frame (B :: Δ₀) (A :: Γ₀)} {labels labels' : List CellId}
      (inner : Deriv (path ++ [Site.liftInner]) (liftedBinder path binder)
        sourceBase residualBase b M R after labels labels') :
      Deriv path binder sourceBase residualBase b (Phrase.lift M) R after labels labels'
  | seq {path binder : Site} {Γ₀ Γ Δ₀ Δ : Ctx} {A B C D : Ty} {g g' h h' : Grade}
      {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ} {b : Frame Δ Γ}
      {M : Code Γ g A} {R : Code Δ h B} {b₁ : Frame (B :: Δ) (A :: Γ)}
      {N : Code (A :: Γ) g' C} {S : Code (B :: Δ) h' D} {after : Frame (D :: Δ₀) (C :: Γ₀)}
      {labels labels₁ labels' : List CellId}
      (first : Deriv (path ++ [Site.bindFirst]) path .refl .refl b M R b₁ labels labels₁)
      (second : Deriv (path ++ [Site.bindBody]) (path ++ [Site.bindBody])
        (.cons sourceBase) (.cons residualBase) b₁ N S after labels₁ labels') :
      Deriv path binder sourceBase residualBase b (Code.bind M N) (Code.bind R S) after labels labels'
  | absorb {path binder : Site} {Γ Δ : Ctx} {V stat obs : Ty} {b : Frame Δ Γ} {index : Var b.latents V}
      {weight : Val Γ (.real .nonneg)} {observation : Val Δ obs}
      {likelihood : Val [V, obs] (.real .nonneg)} {place : Val Δ stat}
      {cells' : Cells (stat :: Δ) b.latents} {reading : Val (b.latents ++ Δ) V}
      {observed : Val (b.latents ++ Δ) obs} {labels : List CellId}
      (scores : ScoresAt b weight reading likelihood observed)
      (reads : PartialRenaming.renameOption reading (dropBack b.latents) = some (.var index))
      (observes : PartialRenaming.renameOption observed (dropFront b.latents) = some observation)
      (observationSafe : Safe observation Measure.Set.univ)
      (family : CellFamily stat V obs) (same : family.likelihood = likelihood)
      (rebase : Cells.Rebase family.toDrawFamily place b.cells index cells')
      (absorbs : family.Absorbs) :
      Deriv path binder .refl .refl b (Phrase.score weight)
        (Phrase.bind (Phrase.score (family.weight.subst (two place observation)))
          (Phrase.ret ((family.move.subst (two place observation)).weaken .unit)))
        ⟨b.latents, cells', .cons .unit (b.reads.weaken stat)⟩ labels labels
  | absorbThrough {path binder : Site} {Γ Δ L : Ctx} {B V param stat obs : Ty} {h : Grade}
      {cells : Cells Δ L} {index : Var L V} {rest : Cells Δ (without L index)}
      {reads : Reads Δ L Γ} {F : CellFamily stat V obs} {place : Val Δ param}
      {statistic : Val (param :: without L index) stat} {observation : Val (L ++ Δ) obs}
      {behind : Val (without L index ++ Δ) obs} {reading : Val (L ++ Δ) V}
      {weight : Val Γ (.real .nonneg)} {program : Code Δ h B} {after : Frame (B :: Δ) (.unit :: Γ)}
      {moved : Cell Δ (without L index) V} {labels labels' : List CellId}
      (scores : ScoresAt ⟨L, cells, reads⟩ weight reading F.likelihood observation)
      (readsAt : PartialRenaming.renameOption reading (dropBack L) = some (.var index))
      (fronted : Cells.Fronted cells index moved rest)
      (cell : moved = ⟨stat, F.toDrawFamily, param, place, statistic⟩)
      (observes : PartialRenaming.renameOption (observation.rename (frontAt L index)) dropHead =
        some behind)
      (behindSafe : Safe behind Measure.Set.univ)
      (absorbs : F.Absorbs)
      (inner : Deriv path binder (.cons .refl) .refl
        ⟨V :: without L index,
          .cons (RePPL.Inference.Marginal.Frame.Through.movedCell F place statistic (RePPL.Inference.Marginal.Frame.Pack.residualOf Δ)
            (behind.subst (RePPL.Inference.Marginal.Frame.Pack.splitImages (without L index)))) rest,
          .cons (RePPL.Inference.Marginal.Frame.Through.weightReading F place statistic (RePPL.Inference.Marginal.Frame.Pack.residualOf Δ)
            (behind.subst (RePPL.Inference.Marginal.Frame.Pack.splitImages (without L index))))
            (reads.rename (frontAt L index) id)⟩
        (Phrase.score (.var .head)) program after (frontLabels labels (depth index)) labels') :
      Deriv path binder .refl .refl ⟨L, cells, reads⟩ (Phrase.score weight) program after labels labels'
  | forceAtBoundary {path binder : Site} {Γ₀ Γ Δ₀ Δ L : Ctx} {A B V stat : Ty} {g h : Grade}
      {F : DrawFamily stat V} {place : Val Δ stat} {cells : Cells Δ L} {index : Var L V}
      {cells' : Cells (V :: Δ) (without L index)} {reads : Reads Δ L Γ}
      {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ}
      {M : Code Γ g A} {R : Code (V :: Δ) h B} {after : Frame (B :: Δ₀) (A :: Γ₀)}
      {labels labels' : List CellId}
      (inner : Nat) (unread : UnreadOutside reads index inner)
      (forcing : Cells.Forced F place cells index cells')
      (forced : Deriv path binder sourceBase (.cons residualBase)
        ⟨without L index, cells', Reads.forcedAt index reads⟩ M R after
        (labels.eraseIdx (depth index)) labels') :
      Deriv path binder sourceBase residualBase ⟨L, cells, reads⟩ M
        (Phrase.bind (F.draw.subst fun | .head => place) R) after labels labels'
  | forceKey {path binder : Site} {Γ₀ Γ Δ₀ Δ L : Ctx} {key stat value obs A B : Ty} {g h : Grade}
      {keyType : Key key}
      {valueEvidence : Ch.Syntax.FirstOrder value} {F : CellFamily stat value obs}
      [decide : DecidableEq (space key).Carrier]
      {place : Val Δ (TableStat key stat value)} {key' : Val Δ key} {rest : Cells Δ L}
      {reads : Reads Δ (.arrow key value :: L) Γ} {sourceBase : Suffix Γ₀ Γ}
      {residualBase : Suffix Δ₀ Δ} {M : Code Γ g A} {R : Code (value :: Δ) h B}
      {after : Frame (B :: Δ₀) (A :: Γ₀)} {table : CellId} {others labels' : List CellId}
      (keySafe : Safe key' Measure.Set.univ)
      (forced : Deriv path binder sourceBase (.cons residualBase)
        ⟨.arrow key value :: L,
          .cons (Cell.root (F.table keyType valueEvidence).toDrawFamily (heldAt keyType place key'))
            (rest.weaken value),
          reads.weaken value⟩ M R after (table :: others) labels') :
      Deriv path binder sourceBase residualBase
        ⟨.arrow key value :: L,
          .cons (Cell.root (F.table keyType valueEvidence).toDrawFamily place) rest, reads⟩ M
        (Phrase.bind (keyDraw keyType F place key') R) after (table :: others) labels'
  | readHeld {path binder : Site} {Γ Δ L : Ctx} {key stat value obs A : Ty}
      {keyType : Key key}
      {valueEvidence : Ch.Syntax.FirstOrder value} {F : CellFamily stat value obs}
      [decide : DecidableEq (space key).Carrier]
      {place : Val Δ (TableStat key stat value)} {key' : Val Δ key}
      {rest : Cells (value :: Δ) L} {reads : Reads (value :: Δ) (.arrow key value :: L) Γ}
      {labels : List CellId}
      (placeSafe : Safe place Measure.Set.univ) (keySafe : Safe key' Measure.Set.univ)
      (read : Val Γ A) (readSafe : Safe read Measure.Set.univ)
      {at_ : Val ((.arrow key value :: L) ++ value :: Δ) key}
      (body : Val (value :: ((.arrow key value :: L) ++ value :: Δ)) A) (bodySafe : Safe body Measure.Set.univ)
      (reading : read.subst reads.subst = body.subst (Substitution.single (Phrase.app (Phrase.var .head) at_)))
      (readsKey : PartialRenaming.renameOption at_ (dropFront (.arrow key value :: L)) =
        some (key'.weaken value)) :
      Deriv path binder .refl .refl (heldFrame keyType valueEvidence F place key' rest reads)
        (Phrase.ret read) (Phrase.ret .unit)
        (heldRead keyType valueEvidence F place key' rest reads body) labels labels
  | front {path binder : Site} {Γ₀ Γ Δ₀ Δ L : Ctx} {A B V : Ty} {g h : Grade}
      {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ}
      {cells : Cells Δ L} {index : Var L V} {moved : Cell Δ (without L index) V}
      {cells' : Cells Δ (without L index)} {reads : Reads Δ L Γ} {M : Code Γ g A}
      {R : Code Δ h B} {after : Frame (B :: Δ₀) (A :: Γ₀)} {labels labels' : List CellId}
      (fronted : Cells.Fronted cells index moved cells')
      (inner : Deriv path binder sourceBase residualBase
        ⟨V :: without L index, .cons moved cells', reads.rename (frontAt L index) id⟩ M R after
        (frontLabels labels (depth index)) labels') :
      Deriv path binder sourceBase residualBase ⟨L, cells, reads⟩ M R after labels labels'
  | alike {path binder : Site} {Γ₀ Γ Δ₀ Δ : Ctx} {A B : Ty} {g h : Grade}
      {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ} {b : Frame Δ Γ}
      {cells' : Cells Δ b.latents} {M : Code Γ g A} {R : Code Δ h B} {after : Frame (B :: Δ₀) (A :: Γ₀)}
      {labels labels' : List CellId}
      (alike : Cells.Alike b.cells cells')
      (inner : Deriv path binder sourceBase residualBase ⟨b.latents, cells', b.reads⟩ M R after labels labels') :
      Deriv path binder sourceBase residualBase b M R after labels labels'
  | transport {path binder : Site} {Γ₀ Γ Δ₀ Δ : Ctx} {A B : Ty} {g h : Grade}
      {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ} {b b' : Frame Δ Γ}
      {M : Code Γ g A} {R : Code Δ h B} {after after' : Frame (B :: Δ₀) (A :: Γ₀)} {labels labels' : List CellId}
      (sameBefore : b = b') (sameAfter : after = after')
      (inner : Deriv path binder sourceBase residualBase b' M R after labels labels') :
      Deriv path binder sourceBase residualBase b M R after' labels labels'
  | closeOver {path binder : Site} {Γ₀ Γ Δ₀ Δ Γ₁ Δ₁ : Ctx} {A B D : Ty} {g h : Grade}
      {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ} {sourceRest : Suffix Γ₁ Γ₀}
      {residualRest : Suffix Δ₁ Δ₀} {sourceKept : Suffix Γ₁ Γ} {residualKept : Suffix Δ₁ Δ}
      {b : Frame Δ Γ} {M : Code Γ g A} {R : Code Δ h B} {mid : Frame (B :: Δ₀) (A :: Γ₀)}
      {pack : Val (B :: Δ₀) D} {after : Frame (D :: Δ₁) (A :: Γ₁)}
      {selected : Cells (B :: Δ₀) after.latents} {labels labels₁ : List CellId}
      (inner : Deriv path binder sourceBase residualBase b M R mid labels labels₁)
      (kept : Thin after.latents mid.latents) (selects : Cells.Selected kept mid.cells selected)
      (cells : mid.Defined → Cells.Through (closingResidual pack residualRest) after.cells selected)
      (reads : mid.Defined → RePPL.Inference.Marginal.Frame.Close.Through.each (closing kept pack residualRest) (Reads.vals _ after.reads)
        (restrict (Reads.vals _ mid.reads) sourceRest))
      (packSafe : mid.Defined → Safe pack Measure.Set.univ) (afterSafe : mid.Defined → after.Defined) :
      Deriv path binder sourceKept residualKept b M
        (Code.bind R ((Code.ret pack).rename (keptVar residualBase))) after labels
        (selectLabels kept labels₁)
  | dropSource {path binder : Site} {Γ₀ Γ Δ₀ Δ : Ctx} {A B : Ty} {g h : Grade}
      (sourceBase : Suffix Γ₀ Γ) {residualBase : Suffix Δ₀ Δ}
      {b : Frame Δ Γ} {M : Code Γ g A} {R : Code Δ h B}
      {b' : Frame (B :: Δ₀) (A :: Γ)} {labels labels' : List CellId}
      (inner : Deriv path binder .refl residualBase b M R b' labels labels') :
      Deriv path binder sourceBase residualBase b M R
        ⟨b'.latents, b'.cells, .cons b'.reads.head (b'.reads.tail.drop sourceBase)⟩ labels labels'
  | tail {path binder : Site} {Γ₀ Γ Δ₀ Δ : Ctx} {A B D : Ty} {g h h' : Grade}
      {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ} {b : Frame Δ Γ}
      {M : Code Γ g A} {R : Code Δ h B} {b₁ : Frame (B :: Δ) (A :: Γ)}
      {S : Code (B :: Δ) h' D} {after : Frame (D :: Δ₀) (A :: Γ₀)}
      {labels labels₁ labels' : List CellId}
      (first : Deriv path binder .refl .refl b M R b₁ labels labels₁)
      (second : Deriv path binder (.cons sourceBase) (.cons residualBase) b₁
        (Code.ret (.var .head)) S after labels₁ labels') :
      Deriv path binder sourceBase residualBase b M (Code.bind R S) after labels labels'
  | settle {path binder : Site} {Γ₀ Γ Δ₀ Δ L : Ctx} {A B V stat obs result : Ty} {g h : Grade}
      {F : CellFamily stat V obs} {place : Val Δ (.sum stat V)} {rest : Cells Δ L}
      {reads : Reads Δ (V :: L) Γ} {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ}
      {M : Code Γ g A} {R : Code (V :: Δ) h B} {b₁ : Frame (B :: V :: Δ) (A :: Γ)}
      {pack : Val (B :: V :: Δ) result} {after : Frame (result :: Δ₀) (A :: Γ₀)}
      {selected : Cells (B :: V :: Δ) after.latents} {cell : CellId} {others labels₁ : List CellId}
      (leaf : Deriv path binder .refl .refl ⟨L, rest.weaken V, Reads.forcedAt .head reads⟩ M R b₁
        others labels₁)
      (kept : Thin after.latents (Frame.hold F (.tail .head) b₁).latents)
      (selects : Cells.Selected kept (Frame.hold F (.tail .head) b₁).cells selected)
      (cells : (Frame.hold F (.tail .head) b₁).Defined →
        Cells.Through (closingResidual pack (.cons residualBase)) after.cells selected)
      (through : (Frame.hold F (.tail .head) b₁).Defined →
        RePPL.Inference.Marginal.Frame.Close.Through.each (closing kept pack (.cons residualBase))
          (Reads.vals _ after.reads)
          (restrict (Reads.vals _ (Frame.hold F (.tail .head) b₁).reads) sourceBase))
      (packSafe : (Frame.hold F (.tail .head) b₁).Defined → Safe pack Measure.Set.univ)
      (afterSafe : (Frame.hold F (.tail .head) b₁).Defined → after.Defined) :
      Deriv path binder sourceBase residualBase ⟨V :: L, .cons (Cell.root F.store.toDrawFamily place) rest, reads⟩ M
        (Phrase.bind (drawAt F.store.toDrawFamily place) (Code.bind R (Code.ret pack))) after
        (cell :: others) (selectLabels kept (cell :: labels₁))
  | case {path binder : Site} {Γ₀ Γ Δ₀ Δ : Ctx} {A B C C' : Ty} {g h₁ h₂ : Grade}
      {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ} {b : Frame Δ Γ}
      {v : Val Γ (.sum C C')} {w : Val Δ (.sum C C')}
      {M₁ : Code (C :: Γ) g A} {M₂ : Code (C' :: Γ) g A}
      {R₁ : Code (C :: Δ) h₁ B} {R₂ : Code (C' :: Δ) h₂ B} {after : Frame (B :: Δ₀) (A :: Γ₀)}
      {labels labels' : List CellId}
      (reads : b.translate v = some w)
      (first : Deriv (path ++ [Site.sumCasesLeft]) (path ++ [Site.sumCasesLeft])
        (.cons sourceBase) (.cons residualBase) (b.pass C) M₁ R₁ after
        labels labels')
      (second : Deriv (path ++ [Site.sumCasesRight]) (path ++ [Site.sumCasesRight])
        (.cons sourceBase) (.cons residualBase) (b.pass C') M₂ R₂ after
        labels labels')
      (vSafe : Safe v Measure.Set.univ) (wSafe : Safe w Measure.Set.univ) :
      Deriv path binder sourceBase residualBase b (Code.sumCases v M₁ M₂)
        (Code.sumCases w (raiseRight h₂ R₁) (raiseLeft h₁ R₂)) after labels labels'
  | join {path binder : Site} {Γ₀ Γ Δ₀ Δ L : Ctx} {A B₁ B₂ C C' : Ty} {g h₁ h₂ : Grade}
      {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ} {b : Frame Δ Γ}
      {v : Val Γ (.sum C C')} {w : Val Δ (.sum C C')}
      {M₁ : Code (C :: Γ) g A} {M₂ : Code (C' :: Γ) g A}
      {R₁ : Code (C :: Δ) h₁ B₁} {R₂ : Code (C' :: Δ) h₂ B₂}
      {cells : Cells (.sum B₁ B₂ :: Δ₀) L} {cells₁ : Cells (B₁ :: Δ₀) L} {cells₂ : Cells (B₂ :: Δ₀) L}
      {reads : Reads (.sum B₁ B₂ :: Δ₀) L (A :: Γ₀)} {reads₁ : Reads (B₁ :: Δ₀) L (A :: Γ₀)}
      {reads₂ : Reads (B₂ :: Δ₀) L (A :: Γ₀)} {labels labels' : List CellId}
      (translates : b.translate v = some w)
      (first : Deriv (path ++ [Site.sumCasesLeft]) (path ++ [Site.sumCasesLeft])
        (.cons sourceBase) (.cons residualBase) (b.pass C) M₁ R₁
        ⟨L, cells₁, reads₁⟩ labels labels')
      (second : Deriv (path ++ [Site.sumCasesRight]) (path ++ [Site.sumCasesRight])
        (.cons sourceBase) (.cons residualBase) (b.pass C') M₂ R₂
        ⟨L, cells₂, reads₂⟩ labels labels')
      (joinsCells : Cells.Joins cells cells₁ cells₂)
      (joinsReads : ∀ {ty : Ty} (boundVar : Var (A :: Γ₀) ty),
        Join.Joins L (reads.subst boundVar) (reads₁.subst boundVar) (reads₂.subst boundVar))
      (vSafe : Safe v Measure.Set.univ) (wSafe : Safe w Measure.Set.univ) :
      Deriv path binder sourceBase residualBase b (Code.sumCases v M₁ M₂)
        (Code.sumCases w
          (raiseRight (Grade.join h₂ .prob) (Code.bind R₁ (Code.ret (inFirst (B₂ := B₂)))))
          (raiseLeft (Grade.join h₁ .prob) (Code.bind R₂ (Code.ret (inSecond (B₁ := B₁))))))
        ⟨L, cells, reads⟩ labels labels'
  | foldM {path binder : Site} {Γ Δ : Ctx} {E S S' : Ty} {g h₀ h₁ : Grade} {b : Frame Δ Γ}
      {initial : Code Γ g S} {step : Code (E :: S :: Γ) g S} {rows : Val Γ (.list E)}
      {initial' : Code Δ h₀ S'} {step' : Code (E :: S' :: Δ) h₁ S'} {rows' : Val Δ (.list E)}
      {invariant : Frame (S' :: Δ) (S :: Γ)} {labels started turned : List CellId}
      (start : Deriv (path ++ [Site.foldMInitial]) (path ++ [Site.foldMInitial])
        .refl .refl b initial initial' invariant labels started)
      (each : Deriv (path ++ [Site.foldMStep]) (path ++ [Site.foldMStep])
        (.cons (.cons .refl)) (.cons (.cons .refl)) (invariant.pass E)
        step step' invariant (carriedLabels path invariant.latents.length) turned)
      (reads : b.translate rows = some rows') (rowsSafe : Safe rows Measure.Set.univ)
      (rowsSafe' : Safe rows' Measure.Set.univ) :
      Deriv path binder .refl .refl b (Code.foldM initial step rows)
        (Code.foldM (raiseRight h₁ initial') (raiseLeft h₀ step') rows') invariant labels
        (carriedLabels path invariant.latents.length)

namespace Deriv

def store {path binder : Site} {Γ₀ Γ Δ₀ Δ : Ctx} {A B : Ty} {g h : Grade}
    {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ} {b : Frame Δ Γ}
    {cells' : Cells Δ b.latents} {M : Code Γ g A} {R : Code Δ h B} {after : Frame (B :: Δ₀) (A :: Γ₀)}
    {labels labels' : List CellId}
    (stored : Cells.Stored b.cells cells')
    (inner : Deriv path binder sourceBase residualBase ⟨b.latents, cells', b.reads⟩ M R after labels labels') :
    Deriv path binder sourceBase residualBase b M R after labels labels' :=
  .alike stored.alike inner

def rooted {path binder : Site} {Γ₀ Γ Δ₀ Δ : Ctx} {A B : Ty} {g h : Grade}
    {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ} {b : Frame Δ Γ}
    {cells' : Cells Δ b.latents} {M : Code Γ g A} {R : Code Δ h B} {after : Frame (B :: Δ₀) (A :: Γ₀)}
    {labels labels' : List CellId}
    (rooted : Rooted.Cells.Rooted b.cells cells')
    (inner : Deriv path binder sourceBase residualBase ⟨b.latents, cells', b.reads⟩ M R after labels labels') :
    Deriv path binder sourceBase residualBase b M R after labels labels' :=
  .alike rooted.alike inner

/-- **A derivation proves its judgment.** -/
theorem sound : ∀ {path binder : Site} {Γ₀ Γ Δ₀ Δ : Ctx} {A B : Ty} {g h : Grade} {sourceBase : Suffix Γ₀ Γ}
    {residualBase : Suffix Δ₀ Δ} {b : Frame Δ Γ} {M : Code Γ g A} {R : Code Δ h B}
    {after : Frame (B :: Δ₀) (A :: Γ₀)} {labels labels' : List CellId},
    Deriv path binder sourceBase residualBase b M R after labels labels' →
      J sourceBase residualBase b M R after := fun derivation =>
  match derivation with
  | .pass reads sourceSafe residualSafe => J.pass reads sourceSafe residualSafe
  | .alias value valueSafe => J.alias value valueSafe
  | .defer draws => J.defer draws
  | .extend chain chains flips => J.extend chain chains flips .head
  | .lift inner => J.lift inner.sound
  | .seq first second => J.seq first.sound second.sound
  | .absorb scores reads observes observationSafe family same rebase absorbs => by
      subst same
      exact J.absorb (rebase.absorbs scores reads observes observationSafe absorbs)
  | .absorbThrough scores readsAt fronted cell observes behindSafe absorbs inner =>
      RePPL.Inference.Marginal.Frame.Exchange.J.exchange
        (RePPL.Inference.Marginal.Frame.Through.restates_at scores readsAt fronted cell observes behindSafe absorbs)
        inner.sound
  | .forceAtBoundary _ _ forcing forced => J.force forcing.forces forced.sound
  | .forceKey (decide := _) keySafe forced => by exact J.force (table_forces _ _ _ keySafe) forced.sound
  | .readHeld (decide := _) placeSafe keySafe read readSafe body bodySafe reading readsKey => by
      exact J.readHeld _ _ _ placeSafe keySafe read readSafe body bodySafe reading readsKey
  | .front fronted inner => RePPL.Inference.Marginal.Frame.Exchange.J.convert (RePPL.Inference.Marginal.Frame.Front.Cells.Fronted.same fronted) inner.sound
  | .alike presented inner => RePPL.Inference.Marginal.Frame.Exchange.J.convert presented.same inner.sound
  | .transport sameBefore sameAfter inner =>
      have sound := inner.sound
      by subst sameBefore sameAfter; exact sound
  | .closeOver inner kept selects cells reads packSafe afterSafe =>
      J.close inner.sound (.pack kept selects cells reads packSafe afterSafe)
  | .dropSource sourceBase inner =>
      RePPL.Inference.Marginal.Frame.Exchange.J.dropSource sourceBase inner.sound
  | .tail first second =>
      RePPL.Inference.Marginal.Frame.Exchange.J.tail first.sound second.sound
  | .settle (F := F) (place := place) (b₁ := b₁) leaf kept selects cells through packSafe afterSafe =>
      J.force (Cells.Forced.forces (F := F.store.toDrawFamily) (place := place) .head)
        (J.close (RePPL.Inference.Marginal.Frame.Exchange.J.convert_exit leaf.sound (Frame.hold_same F (.tail .head) b₁))
          (.pack kept selects cells through packSafe afterSafe))
  | .case reads first second vSafe wSafe => J.case reads first.sound second.sound vSafe wSafe
  | .join translates first second joinsCells joinsReads vSafe wSafe =>
      J.join translates first.sound second.sound joinsCells joinsReads vSafe wSafe
  | .foldM start each reads rowsSafe rowsSafe' => J.foldM start.sound each.sound reads rowsSafe rowsSafe'

/-- Whether a statement only returns: a `return`, a `lift` of one, or a
`bind` of two. It reads the statement's spine and nothing below a value, so a
call is seen through to its callee's head, and a call whose callee only returns
is a return. A statement whose head is a parameter does not reduce, so strict
is undecided there and refuses the derivation. -/
abbrev onlyReturns {context : Ctx} {judgment : Judgment} : Phrase context judgment → Bool :=
  Ch.Syntax.Let.onlyReturns

/-- Whether a derivation derives a statement that only returns, read off the
statement, not off the rule that derived it. -/
def returns {path binder : Site} {Γ₀ Γ Δ₀ Δ : Ctx} {A B : Ty} {g h : Grade} {sourceBase : Suffix Γ₀ Γ}
    {residualBase : Suffix Δ₀ Δ} {b : Frame Δ Γ} {M : Code Γ g A} {R : Code Δ h B}
    {after : Frame (B :: Δ₀) (A :: Γ₀)} {labels labels' : List CellId}
    (_ : Deriv path binder sourceBase residualBase b M R after labels labels') : Bool :=
  onlyReturns M

/-- What a derivation realizes. `tail` says only returns follow the statement
in its block, up to the innermost turn; `outer` is the size of the source
context outside that turn. A draw is at its cell's boundary when the statement
it is made at returns, only returns follow, and, inside a turn, the
constructor carries the proof that no variable from outside the turn reads the
cell (`forceAtBoundary`). -/
noncomputable def footprint (tail : Bool) (outer : Option Nat) : ∀ {path binder : Site} {Γ₀ Γ Δ₀ Δ : Ctx} {A B : Ty} {g h : Grade} {sourceBase : Suffix Γ₀ Γ}
    {residualBase : Suffix Δ₀ Δ} {b : Frame Δ Γ} {M : Code Γ g A} {R : Code Δ h B}
    {after : Frame (B :: Δ₀) (A :: Γ₀)} {labels labels' : List CellId},
    Deriv path binder sourceBase residualBase b M R after labels labels' → List Mark := fun derivation =>
  match derivation with
  | .pass .. | .alias .. | .defer .. | .extend .. | .absorb .. => []
  | .readHeld (decide := _) .. => []
  | .lift inner => footprint tail outer inner
  | .seq first second => footprint (tail && second.returns) outer first ++ footprint tail outer second
  | .absorbThrough _ _ _ _ _ _ _ inner => footprint tail outer inner
  | .forceAtBoundary (Γ := Γ) (index := index) (labels := labels) inner _ _ forced =>
      ⟨.whole (labels.getD (depth index) { site := [] }),
        tail && forced.returns && outer.all (fun size => inner ≤ Γ.length - size)⟩ ::
        footprint tail outer forced
  | .forceKey (decide := _) (table := table) _ forced =>
      ⟨.atKey table, tail && forced.returns && outer.isNone⟩ :: footprint tail outer forced
  | .front _ inner => footprint tail outer inner
  | .alike _ inner => footprint tail outer inner
  | .transport _ _ inner => footprint tail outer inner
  | .closeOver inner .. => footprint tail outer inner
  | .dropSource _ inner => footprint tail outer inner
  | .tail first second => footprint (tail && second.returns) outer first ++ footprint tail outer second
  | .settle (cell := cell) leaf .. =>
      ⟨.whole cell, tail && leaf.returns && outer.isNone⟩ :: footprint tail outer leaf
  | .case _ first second .. => footprint tail outer first ++ footprint tail outer second
  | .join _ first second .. => footprint tail outer first ++ footprint tail outer second
  | .foldM (Γ := Γ) start each .. => footprint false outer start ++ footprint true (some (Γ.length + 2)) each

/-- **Strict.** Every latent the derivation draws, it draws at its own
boundary. -/
noncomputable def strict {path binder : Site} {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ}
    {b : Frame Δ Γ} {M : Code Γ g A} {R : Code Δ h B} {after : Frame (B :: Δ₀) (A :: Γ₀)}
    {labels labels' : List CellId}
    (derivation : Deriv path binder sourceBase residualBase b M R after labels labels') : Bool :=
  (derivation.footprint true none).all (·.atBoundary)

/-- A variable's position is below its context's length. -/
theorem depth_lt_length {L : Ctx} {V : Ty} : (v : Var L V) → depth v < L.length
  | .head => Nat.zero_lt_succ _
  | .tail inner => Nat.succ_lt_succ (depth_lt_length inner)

/-- A force outside any turn: `forceAtBoundary` at a bound past every source
variable, so no variable is asked about. -/
def forceAt {path binder : Site} {Γ₀ Γ Δ₀ Δ L : Ctx} {A B V stat : Ty} {g h : Grade}
    {F : DrawFamily stat V} {place : Val Δ stat} {cells : Cells Δ L} {index : Var L V}
    {cells' : Cells (V :: Δ) (without L index)} {reads : Reads Δ L Γ}
    {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ}
    {M : Code Γ g A} {R : Code (V :: Δ) h B} {after : Frame (B :: Δ₀) (A :: Γ₀)}
    {labels labels' : List CellId}
    (forcing : Cells.Forced F place cells index cells')
    (forced : Deriv path binder sourceBase (.cons residualBase)
      ⟨without L index, cells', Reads.forcedAt index reads⟩ M R after
      (labels.eraseIdx (depth index)) labels') :
    Deriv path binder sourceBase residualBase ⟨L, cells, reads⟩ M
      (Phrase.bind (F.draw.subst fun | .head => place) R) after labels labels' :=
  .forceAtBoundary (Γ.length + 1)
    (fun boundVar reaches => absurd reaches (Nat.not_le.mpr (Nat.lt_succ_of_lt (depth_lt_length boundVar))))
    forcing forced

/-- `transport` at the frame before. -/
def entry {path binder : Site} {Γ₀ Γ Δ₀ Δ : Ctx} {A B : Ty} {g h : Grade}
    {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ} {b b' : Frame Δ Γ}
    {M : Code Γ g A} {R : Code Δ h B} {after : Frame (B :: Δ₀) (A :: Γ₀)} {labels labels' : List CellId}
    (same : b = b') (inner : Deriv path binder sourceBase residualBase b' M R after labels labels') :
    Deriv path binder sourceBase residualBase b M R after labels labels' :=
  .transport same rfl inner

/-- `transport` at the frame after. -/
def exit {path binder : Site} {Γ₀ Γ Δ₀ Δ : Ctx} {A B : Ty} {g h : Grade}
    {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ} {b : Frame Δ Γ}
    {M : Code Γ g A} {R : Code Δ h B} {after after' : Frame (B :: Δ₀) (A :: Γ₀)} {labels labels' : List CellId}
    (same : after = after') (inner : Deriv path binder sourceBase residualBase b M R after labels labels') :
    Deriv path binder sourceBase residualBase b M R after' labels labels' :=
  .transport rfl same inner

end Deriv

section Pins

variable {Γ Δ : Ctx} {V stat result : Ty} {F : DrawFamily stat V} {place : Val Δ stat}
  {reads : Reads Δ [V] Γ} {value : Val Γ V} {M' : Code (V :: Δ) .prob V}
  {pack : Val (V :: V :: Δ) result} {after : Frame (result :: Δ) (V :: Γ)}
  (translates : Frame.translate ⟨[], Cells.weaken V .nil, Reads.forcedAt .head reads⟩
    (Phrase.ret value : Code Γ .prob V) = some M')
  (sourceSafe : Safe (Phrase.ret value : Code Γ .prob V) Measure.Set.univ)
  (residualSafe : Safe M' Measure.Set.univ)
  {selected : Cells (V :: V :: Δ) after.latents}
  (kept : Thin after.latents (Frame.pass ⟨[], Cells.weaken V .nil, Reads.forcedAt .head reads⟩ V).latents)
  (selects : Cells.Selected kept (Frame.pass ⟨[], Cells.weaken V .nil, Reads.forcedAt .head reads⟩ V).cells
    selected)
  (cells : (Frame.pass ⟨[], Cells.weaken V .nil, Reads.forcedAt .head reads⟩ V).Defined →
    Cells.Through (closingResidual pack (.cons .refl)) after.cells selected)
  (through : (Frame.pass ⟨[], Cells.weaken V .nil, Reads.forcedAt .head reads⟩ V).Defined →
    RePPL.Inference.Marginal.Frame.Close.Through.each (closing kept pack (.cons .refl)) (Reads.vals _ after.reads)
      (restrict (Reads.vals _ (Frame.pass ⟨[], Cells.weaken V .nil, Reads.forcedAt .head reads⟩ V).reads) .refl))
  (packSafe : (Frame.pass ⟨[], Cells.weaken V .nil, Reads.forcedAt .head reads⟩ V).Defined →
    Safe pack Measure.Set.univ)
  (afterSafe : (Frame.pass ⟨[], Cells.weaken V .nil, Reads.forcedAt .head reads⟩ V).Defined → after.Defined)

/-- A cell drawn at a return that ends its block: the footprint names it, at
its boundary. The return is derived by `pass`, the rule for any statement read
through the frame: whether it returns is read off the statement. -/
example :
    (Deriv.forceAt (path := []) (binder := []) (labels := [{ site := [0] }])
        (Cells.Forced.head (F := F) (place := place) (rest := .nil))
        (Deriv.closeOver (sourceKept := .refl) (residualKept := .cons .refl) (Deriv.pass translates sourceSafe residualSafe) kept selects
          cells through packSafe afterSafe)).footprint true none =
      [⟨.whole { site := [0] }, true⟩] := rfl

/-- The same draw with a statement after it that does not only return: the
footprint names the cell, not at its boundary, and strict refuses. -/
example :
    (Deriv.forceAt (path := []) (binder := []) (labels := [{ site := [0] }])
        (Cells.Forced.head (F := F) (place := place) (rest := .nil))
        (Deriv.closeOver (sourceKept := .refl) (residualKept := .cons .refl) (Deriv.pass translates sourceSafe residualSafe) kept selects
          cells through packSafe afterSafe)).footprint false none =
      [⟨.whole { site := [0] }, false⟩] := rfl

/-- **Open: a carried cell drawn at a turn's end.** Inside a turn of the loop at
`[7]`, the cell the invariant carries at position 0, drawn at the turn's last
statement with no variable from outside the turn reading it, is at its boundary.
This is today's footprint and an open question; to flip it, the turn's
boundary flag in `footprint` excludes carried labels, and this pin's flag
becomes `false`. -/
theorem carriedDrawAtTurnEnd_atBoundary (unread : UnreadOutside reads .head 0) (outer : Nat) :
    (Deriv.forceAtBoundary (path := [7]) (binder := [7]) (labels := carriedLabels [7] 1) 0 unread
        (Cells.Forced.head (F := F) (place := place) (rest := .nil))
        (Deriv.closeOver (sourceKept := .refl) (residualKept := .cons .refl) (Deriv.pass translates sourceSafe residualSafe) kept selects
          cells through packSafe afterSafe)).footprint true (some outer) =
      [⟨.whole { site := [7], carried := some 0 }, true⟩] := by
  show ([⟨.whole { site := [7], carried := some 0 }, true && true && decide (0 ≤ Γ.length - outer)⟩] : List Mark) = _
  simp

/-- A frame replaced by an equal one leaves the footprint as it was, by
evaluation alone, whatever the equality's proof. -/
example {path binder : Site} {Γ₀ Γ Δ₀ Δ : Ctx} {A B : Ty} {g h : Grade}
    {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ} {b : Frame Δ Γ}
    {M : Code Γ g A} {R : Code Δ h B} {after after' : Frame (B :: Δ₀) (A :: Γ₀)} {labels labels' : List CellId}
    (same : after = after') (inner : Deriv path binder sourceBase residualBase b M R after labels labels')
    (tail : Bool) (outer : Option Nat) :
    (Deriv.exit same inner).footprint tail outer = inner.footprint tail outer := rfl

end Pins

end RePPL.Inference.Marginal.Marginalize.Deriv

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
