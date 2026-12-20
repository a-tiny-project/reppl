module

public import RePPL.Ch.Syntax.Walk
public import RePPL.Ch.Syntax.Walk.PhraseEq

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Walk.Same

open Ch Ch.Syntax.Core Ch.Syntax.Type

/-- Whether two literals of one form are equal: decided for Boolean, natural,
real and atom literals, and `false` for index and tensor literals. -/
def literalCompare {ty : Ty} (form : LiteralForm .top ty) : form.Carrier → form.Carrier → Bool :=
  match form with
  | .bool => fun left right => decide (left = right)
  | .nat => fun left right => decide (left = right)
  | .real _ => fun left right => decide (left = right)
  | .atom => fun left right => decide (left = right)
  | .index _ | .tensor _ _ => fun _ _ => false

def sameFoldAlgebra : Phrase.LazyAlgebra (fun _ _ _ => Bool) where
  var _ := true
  unit := true
  atomEq _ _ left right := left () && right ()
  indexEq _ _ left right := left () && right ()
  indexArith _ _ _ left right := left () && right ()
  literal form value := literalCompare form value value
  pair _ _ left right := left () && right ()
  projectFirst _ child := child ()
  projectSecond _ child := child ()
  inl _ child := child ()
  inr _ child := child ()
  valueSumCases _ _ _ scrutinee left right := scrutinee () && (left () && right ())
  lam _ body := body ()
  app _ _ function value := function () && value ()
  ite _ _ _ condition left right := condition () && (left () && right ())
  nullary _ := true
  unary _ _ child := child ()
  binary _ _ _ left right := left () && right ()
  reduce _ _ _ child := child ()
  tabulate _ body := body ()
  tensorIndex _ _ tensor index := tensor () && index ()
  dotGeneral _ _ _ _ _ lhs rhs := lhs () && rhs ()
  scatterAdd _ _ _ _ baseTensor indices updates := baseTensor () && (indices () && updates ())
  roll _ child := child ()
  unroll _ _ child := child ()
  fold _ _ _ algebra tree := algebra () && tree ()
  argsNil := false
  argsCons _ _ _ _ := false
  ret _ _ := false
  prim _ _ _ := false
  lift _ _ := false
  bind _ _ _ _ := false
  score _ _ := false
  sumCases _ _ _ _ _ _ := false
  superpose _ _ _ := false
  mem _ _ _ := false
  memRec _ _ _ _ _ _ := false
  vmap _ _ _ _ := false
  thunk _ _ := false
  force _ _ := false
  promote _ _ := false
  fail := false
  fix _ _ _ _ := false
  rankFix _ _ _ _ _ _ _ := false
  foldM _ _ _ _ _ _ := false
  normalizeTotal _ _ := false

/-- Whether two terms are the same term, over every value constructor, with
literals compared by `literalCompare` and `thunk` answering `false`, as does
every code and argument-list constructor. -/
def sameFold {context : Ctx} {judgment : Judgment} (term other : Phrase context judgment) : Bool :=
  Phrase.walkLazy sameFoldAlgebra term && decide (term = other)

/-- A `true` answer is an equality. -/
theorem sameFold_sound :
    ∀ {context : Ctx} {judgment : Judgment} (term other : Phrase context judgment),
      sameFold term other = true → term = other := by
  intro context judgment term other answer
  simp only [sameFold, Bool.and_eq_true, decide_eq_true_eq] at answer
  exact answer.2

end RePPL.Ch.Syntax.Walk.Same
