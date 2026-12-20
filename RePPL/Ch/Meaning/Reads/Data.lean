module

public import RePPL.Ch.Meaning.Reads
public import RePPL.Ch.Meaning.Safe.List
meta import Trust.Claim

/-!
# Readings of data

A roll reads as the tree of its layer's reading, an unroll as the root layer
of its tree's reading, and a fold as the fold of its tree's reading under its
algebra's. A list view is the unroll of a list. None asks anything of the
fields' types.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Reads

open Probability Probability.QuasiBorel
open Safe (Region)

variable {context : Syntax.Core.Ctx} {region : Region context}

/-- ROLL. A roll reads as the tree of its layer's reading. -/
@[trust_claim] theorem roll {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} {sort : Nat}
    {child : Syntax.Core.Phrase context (.val (Syntax.Type.Ty.layer children fields sort))}
    {reading : Hom region.space (Space.Types.space (Syntax.Type.Ty.layer children fields sort))}
    (reads : Reads child region reading) :
    Reads (Syntax.Core.Phrase.roll child) region
      (Hom.comp (Space.Data.roll fields sort) reading) :=
  ⟨Safe.roll reads.safe, fun point =>
    (Safe.rollOn_apply child (Safe.roll reads.safe) reads.safe point).trans
      (congrArg (Space.Data.roll fields sort) (reads.apply reads.safe point))⟩

/-- UNROLL. An unroll reads as the root layer of its tree's reading. -/
@[trust_claim] theorem unroll {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} {sort : Nat}
    {child : Syntax.Core.Phrase context (.val (.data children fields sort))}
    {reading : Hom region.space (Space.Types.space (.data children fields sort))}
    (reads : Reads child region reading) :
    Reads (Syntax.Core.Phrase.unroll child ⟨rfl⟩) region
      (Hom.comp (Space.Data.unroll fields sort) reading) :=
  ⟨Safe.unroll reads.safe, fun point =>
    (Safe.unrollOn_apply child (Safe.unroll reads.safe) reads.safe point).trans
      (congrArg (Space.Data.unroll fields sort) (reads.apply reads.safe point))⟩

/-- FOLD. A fold reads as the fold of its tree's reading under its algebra's. -/
@[trust_claim] theorem fold {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} {results : List Syntax.Type.Ty} {sort : Nat}
    {algebra : Syntax.Core.Phrase context (.val (Syntax.Type.Ty.algebra fields results))}
    {tree : Syntax.Core.Phrase context (.val (.data children fields sort))}
    {algebraReading : Hom region.space
      (Space.Types.space (Syntax.Type.Ty.algebra fields results))}
    {treeReading : Hom region.space (Space.Types.space (.data children fields sort))}
    (algebraReads : Reads algebra region algebraReading)
    (treeReads : Reads tree region treeReading) :
    Reads (Syntax.Core.Phrase.fold algebra tree ⟨rfl⟩) region
      (Hom.comp (Space.Data.fold fields results sort)
        (Space.pair treeReading algebraReading)) :=
  ⟨Safe.fold algebraReads.safe treeReads.safe, fun point =>
    (Safe.foldOn_apply algebra tree (Safe.fold algebraReads.safe treeReads.safe)
        algebraReads.safe treeReads.safe point).trans
      (congrArg (Space.Data.fold fields results sort)
        (Prod.ext (treeReads.apply treeReads.safe point)
          (algebraReads.apply algebraReads.safe point)))⟩

/-- LIST VIEW. A view reads as the root layer of its list's reading: at each
point, nothing for the empty list and the head beside the tail for a cell
(`Safe.List.listViewOn_apply`). -/
@[trust_claim] theorem listView {element : Syntax.Type.Ty}
    {child : Syntax.Core.Val context (.list element)}
    {reading : Hom region.space (Space.Types.space (.list element))}
    (reads : Reads child region reading) :
    Reads (Syntax.Core.Phrase.listView child) region
      (Hom.comp (Space.Data.unroll (Syntax.List.Declaration.fields element) 0) reading) :=
  Reads.unroll reads

end RePPL.Ch.Meaning.Reads
