module

public import RePPL.Ch.Meaning.Measurable.ValueEvidence

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Encoded.Observable

open Ch Ch.Syntax Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Probability.Real

noncomputable def churchIntegrand {ty : Ty} (test : Val [ty] (.real .nonneg))
    (pure : Syntax.Core.Pure test := by rfl) (outcome : ty.denote base) : ENNReal :=
  ENNReal.finite (test.eval base pure (outcome, ()))

def testRenaming {ty : Ty} {context : Ctx} : Renaming [ty] (ty :: context)
  | _, .head => .head

def testIn {ty : Ty} (test : Val [ty] (.real .nonneg)) (context : Ctx) :
    Val (ty :: context) (.real .nonneg) :=
  test.rename testRenaming

theorem testIn_pure {ty : Ty} {context : Ctx} {test : Val [ty] (.real .nonneg)}
    (pure : Core.Pure test) : Core.Pure (testIn test context) :=
  (Phrase.admitted_rename _ _).trans pure

end RePPL.Inference.Exact.Encoded.Observable
