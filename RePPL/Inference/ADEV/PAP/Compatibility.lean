module

public import RePPL.Ch.Carrier.PAP.Fragment

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.ADEV.PAP.Compatibility

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.PAP.Fragment

@[reducible] def _root_.RePPL.Ch.Syntax.Core.UnaryOp.TangentCompatible :
    {argument result : Ty} → UnaryOp argument result → Prop
  | _, _, .normalCdf | _, _, .logistic | _, _, .lgamma => False
  | _, _, .classify d => d.CanCarryTangent
  | _, _, _ => True

@[reducible] def numericPolicy : NumericPolicy where
  operator := UnaryOp.TangentCompatible
  codeCase := fun _ => True

abbrev _root_.RePPL.Ch.Syntax.Core.Phrase.ADEVCompatible {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Prop :=
  phrase.NumericFragmentWith numericPolicy

@[reducible] def preservedMainPolicy : NumericPolicy where
  operator := UnaryOp.TangentCompatible
  codeCase := UnaryOp.TangentCompatible

theorem preserved_main_inclusion {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (fragment : phrase.NumericFragmentWith preservedMainPolicy) :
    phrase.NumericFragment ∧ phrase.ADEVCompatible :=
  ⟨fragment.semantic,
    Phrase.NumericFragmentWith.map (first := preservedMainPolicy) (second := numericPolicy)
      ⟨fun _ holds => holds, fun _ _ => trivial⟩ phrase fragment⟩

end RePPL.Inference.ADEV.PAP.Compatibility
