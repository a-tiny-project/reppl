module

public import RePPL.Ch.Syntax.Core

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Syntax.GradeCoherence

inductive GradeCoherent : {context : Core.Ctx} → {grade : Type.Grade} → {result : Type.Ty} →
    Core.Code context grade result → Core.Code context .prob result → Prop where
  | identity {context : Core.Ctx} {result : Type.Ty} (code : Core.Code context .prob result) :
      GradeCoherent code code
  | lift {context : Core.Ctx} {result : Type.Ty} (code : Core.Code context .prob result) :
      GradeCoherent (.lift code) code
  | bind {context : Core.Ctx} {left right : Type.Grade} {first result : Type.Ty}
      {source : Core.Code context left first} {probabilitySource : Core.Code context .prob first}
      {body : Core.Code (first :: context) right result}
      {probabilityBody : Core.Code (first :: context) .prob result} :
      GradeCoherent source probabilitySource → GradeCoherent body probabilityBody →
      GradeCoherent (.bind source body) (.bind probabilitySource probabilityBody)

end RePPL.Ch.Syntax.GradeCoherence
