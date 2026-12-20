module

public import RePPL.Choir.Law.Data
public import RePPL.Choir.Law.Table.Agreement

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law.Table.Data

open RePPL.Ch RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type Probability.QuasiBorel Law.Data

noncomputable section

variable {atomic : Agreement.AtomicRelation}

theorem foldData_agrees {children : Children} (fields : Fields children) (results : List Ty)
    {algebra : Dialect.Value (Ty.algebra fields results)}
    {semanticAlgebra : (Meaning.Space.Types.space (Ty.algebra fields results)).Carrier}
    (algebraRelated : Agreement atomic (Ty.algebra fields results) algebra semanticAlgebra)
    {sort : Nat} {value : Dialect.Value (.data children fields sort)}
    {point : (Meaning.Space.Types.space (.data children fields sort)).Carrier}
    (related : Agreement atomic (.data children fields sort) value point)
    {answer : Dialect.Value (results.getD sort .unit)}
    (ran : Semantics.Data.foldData (Semantics.Data.algebraStep fields results algebra) value =
      some answer) :
    Agreement atomic (results.getD sort .unit) answer
      (Meaning.Space.Data.fold fields results sort (point, semanticAlgebra)) := by
  change Probability.Tree.Lift _ value point at related
  induction related with
  | node ctor fieldRelated _ induction =>
      change (Semantics.Data.foldNode (Semantics.Data.algebraStep fields results algebra) _ _) = some answer at ran
      unfold Semantics.Data.foldNode at ran
      obtain ⟨kids, kidsFound, stepped⟩ := Option.bind_eq_some_iff.mp ran
      have childrenFound := (Probability.Fin.optionPi_eq_some _ _).mp kidsFound
      exact algebraArrow_agrees _ fields _ algebraRelated _
        (layerClose_agrees _ fields _
          (.mk ctor fieldRelated fun index => induction index (childrenFound index)))
        stepped

end

end RePPL.Choir.Law.Table.Data
