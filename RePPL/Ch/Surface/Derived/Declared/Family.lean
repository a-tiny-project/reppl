module

import RePPL.Ch.Surface.Core
import RePPL.Ch.Surface.Notation.Core
public import RePPL.Ch.Surface.Derived.Declared.Attempt

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Surface.Derived.Declared.Family

variable {children : Syntax.Type.Children}

def seedTypes (seed : Syntax.Type.Ty) : Nat → Syntax.Type.Ty := fun _ => seed

def seedLayer (fields : Syntax.Type.Fields children) (seed : Syntax.Type.Ty) (sort : Nat) :
    Syntax.Type.Ty :=
  fields.layerOver (seedTypes seed) sort

def generationGrade (attempt : Bool) : Syntax.Type.Grade := if attempt then .prob else .sfin

def generationType (fields : Syntax.Type.Fields children) (seed : Syntax.Type.Ty) (attempt : Bool)
    (sort : Nat) : Syntax.Type.Ty :=
  if attempt then .sum .unit (seedLayer fields seed sort) else seedLayer fields seed sort

inductive GenerationPrograms (fields : Syntax.Type.Fields children) (seed : Syntax.Type.Ty) (context : Syntax.Core.Ctx)
    (attempt : Bool) : Nat → Type where
  | nil : GenerationPrograms fields seed context attempt children.length
  | cons {offset : Nat} :
      Syntax.Core.Code (seed :: context) (generationGrade attempt) (generationType fields seed attempt offset) →
      GenerationPrograms fields seed context attempt (Nat.succ offset) →
      GenerationPrograms fields seed context attempt offset

def generationDefault (fields : Syntax.Type.Fields children) (seed : Syntax.Type.Ty)
    (context : Syntax.Core.Ctx) (attempt : Bool) (sort : Nat) :
    Syntax.Core.Code (seed :: context) (generationGrade attempt)
      (generationType fields seed attempt sort) :=
  match attempt with
  | true => ch% pure none
  | false => ch% fail

def GenerationPrograms.select {fields : Syntax.Type.Fields children} {seed : Syntax.Type.Ty}
    {context : Syntax.Core.Ctx} {attempt : Bool} :
    {offset : Nat} →
      GenerationPrograms fields seed context attempt offset →
      (sort : Nat) →
      Syntax.Core.Code (seed :: context) (generationGrade attempt)
        (generationType fields seed attempt sort)
  | _, .nil, sort => generationDefault fields seed context attempt sort
  | offset, .cons arm rest, sort =>
      if equality : sort = offset then equality ▸ arm else rest.select sort

def generationFamily {fields : Syntax.Type.Fields children} {seed : Syntax.Type.Ty}
    {context : Syntax.Core.Ctx} {attempt : Bool}
    (programs : GenerationPrograms fields seed context attempt 0) :
    (sort : Nat) →
      Syntax.Core.Code (seed :: context) (generationGrade attempt)
        (generationType fields seed attempt sort) :=
  programs.select

end RePPL.Ch.Surface.Derived.Declared.Family
