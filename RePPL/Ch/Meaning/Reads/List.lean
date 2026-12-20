module

public import RePPL.Ch.Meaning.Reads
public import RePPL.Ch.Meaning.Safe.List
public import RePPL.Ch.Meaning.Safe.Values
meta import Trust.Claim

/-!
# Readings of lists

A list cell and a list fold are morphisms of their parts: each is the meaning
of the construct at variables, read at the environment its parts make
(`consValue`, `foldValue`). A cell then reads as `consValue` at its head's and
tail's readings and a fold as `foldValue` at its step's, initial value's and
list's readings, at any element and result type.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning

open Probability Probability.QuasiBorel
open Safe (Region)

namespace Safe.List

/-- A list cell as a morphism of its head and tail. -/
@[trust_claim] noncomputable def consValue (element : Syntax.Type.Ty) :
    Hom (Space.product (Space.Types.space element) (Space.Types.space (.list element)))
      (Space.Types.space (.list element)) :=
  Hom.comp
    (Safe.Meaning.meaning
      (Syntax.Core.Phrase.listCons (context := [element, .list element])
        (.var .head) (.var (.tail .head)))
      (Safe.listCons (Safe.var _) (Safe.var _)))
    (Space.pair (Space.first _ _) (Space.pair (Space.second _ _) (Space.terminate _)))

/-- A cell is its head before its tail's entries. -/
@[trust_claim] theorem consValue_apply (element : Syntax.Type.Ty)
    (head : (Space.Types.space element).Carrier)
    (tail : (Space.Types.space (.list element)).Carrier) :
    consValue element (head, tail) =
      FirstOrder.List.encode (head :: FirstOrder.List.decode tail) := by
  refine (Safe.Rules.listCons_apply (context := [element, .list element]) (.var .head)
    (.var (.tail .head)) _ (Safe.var _) (Safe.var _) (head, tail, ())).trans ?_
  rw [Safe.Values.var_apply, Safe.Values.var_apply]
  rfl

/-- A list fold as a morphism of its step, initial value and list. -/
@[trust_claim] noncomputable def foldValue (element result : Syntax.Type.Ty) :
    Hom
      (Space.product (Space.Types.space (.arrow element (.arrow result result)))
        (Space.product (Space.Types.space result) (Space.Types.space (.list element))))
      (Space.Types.space result) :=
  Hom.comp
    (Safe.Meaning.meaning
      (Syntax.Core.Phrase.listFold
        (context := [.arrow element (.arrow result result), result, .list element])
        (.var .head) (.var (.tail .head)) (.var (.tail (.tail .head))))
      (Safe.listFold (Safe.var _) (Safe.var _) (Safe.var _)))
    (Space.pair (Space.first _ _)
      (Space.pair (Hom.comp (Space.first _ _) (Space.second _ _))
        (Space.pair (Hom.comp (Space.second _ _) (Space.second _ _)) (Space.terminate _))))

/-- A fold is the right fold of its step over its list's entries. -/
@[trust_claim] theorem foldValue_apply (element result : Syntax.Type.Ty)
    (step : (Space.Types.space (.arrow element (.arrow result result))).Carrier)
    (initial : (Space.Types.space result).Carrier)
    (values : (Space.Types.space (.list element)).Carrier) :
    foldValue element result (step, initial, values) =
      (FirstOrder.List.decode values).foldr (fun head rest => step head rest) initial := by
  refine (Safe.Values.listFold_apply
    (context := [.arrow element (.arrow result result), result, .list element]) (.var .head)
    (.var (.tail .head)) (.var (.tail (.tail .head))) _ (Safe.var _) (Safe.var _) (Safe.var _)
    (step, initial, values, ())).trans ?_
  rw [Safe.Values.var_apply, Safe.Values.var_apply, Safe.Values.var_apply]
  rfl

end Safe.List

namespace Reads

variable {context : Syntax.Core.Ctx} {region : Region context}

/-- The empty list denotes the empty list in every environment. -/
@[trust_claim] theorem listNil {element : Syntax.Type.Ty} (region : Region context) :
    Reads (Syntax.Core.Phrase.listNil (context := context) (element := element)) region
      (Hom.constant region.space (Space.Types.space (.list element))
        (FirstOrder.List.encode [])) :=
  ⟨Safe.listNil, fun point => Safe.List.listNilOn_apply Safe.listNil point⟩

/-- Construct a list cell from the readings of its head and tail. -/
@[trust_claim] theorem listCons {element : Syntax.Type.Ty}
    {head : Syntax.Core.Val context element} {tail : Syntax.Core.Val context (.list element)}
    {headReading : Hom region.space (Space.Types.space element)}
    {tailReading : Hom region.space (Space.Types.space (.list element))}
    (headReads : Reads head region headReading) (tailReads : Reads tail region tailReading) :
    Reads (Syntax.Core.Phrase.listCons head tail) region
      (Hom.comp (Safe.List.consValue element) (Space.pair headReading tailReading)) :=
  ⟨Safe.listCons headReads.safe tailReads.safe, fun point => by
    rw [Safe.List.listConsOn_apply head tail _ headReads.safe tailReads.safe point,
      headReads.apply, tailReads.apply]
    exact (Safe.List.consValue_apply element _ _).symm⟩

/-- Fold the interpretation of the step over the interpreted list, starting
with the value of the initial expression. -/
@[trust_claim] theorem listFold {element result : Syntax.Type.Ty}
    {step : Syntax.Core.Val context (.arrow element (.arrow result result))}
    {initial : Syntax.Core.Val context result} {values : Syntax.Core.Val context (.list element)}
    {stepReading : Hom region.space (Space.Types.space (.arrow element (.arrow result result)))}
    {initialReading : Hom region.space (Space.Types.space result)}
    {valuesReading : Hom region.space (Space.Types.space (.list element))}
    (stepReads : Reads step region stepReading) (initialReads : Reads initial region initialReading)
    (valuesReads : Reads values region valuesReading) :
    Reads (Syntax.Core.Phrase.listFold step initial values) region
      (Hom.comp (Safe.List.foldValue element result)
        (Space.pair stepReading (Space.pair initialReading valuesReading))) :=
  ⟨Safe.listFold stepReads.safe initialReads.safe valuesReads.safe, fun point => by
    rw [Safe.List.listFoldOn_apply step initial values _ stepReads.safe initialReads.safe
        valuesReads.safe point,
      stepReads.apply, initialReads.apply, valuesReads.apply]
    exact (Safe.List.foldValue_apply element result _ _ _).symm⟩

end Reads

end RePPL.Ch.Meaning
