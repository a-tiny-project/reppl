module

public import RePPL.Ch.Defun.Records
public import RePPL.Ch.Defun.Translate
public import RePPL.Ch.Defun.Realize
public import RePPL.Ch.Defun.Semantics
public import RePPL.Ch.Defun.Law
public import RePPL.Ch.Defun.Compile

@[expose] public section

/-!
# Defunctionalization

Defunctionalization turns a program whose closures escape into a first-order
program with the same law. Each escaping `lam` or `thunk` becomes a record: a
tag that names its site, with a tuple of the locals the site captures. Each
`app` or `force` of a record becomes a case over its key's sites, inlined at
the call. A lambda that a binding form consumes stays literal: a beta redex,
or a fold's algebra, one lambda per sort. The program context, where the
parameters live, is never captured, because every call can read it.

- `Records`: closure types (keys), site layouts, the records that replace
  closures, and their ranks.
- `Translate`: the relation `Translates` between a source phrase and its
  translation, against fixed records and site bodies.
- `Realize`: each record read back as the closure it stands for.
- `Semantics`: the meanings the square reads.
- `Law`: every derivation keeps the square, and at a boundary with no closure
  type the translation has the source's law (`lawRefines`).
- `Compile`: plans, site bodies, and the untrusted compiler that finds a plan
  or names a refusal.

The law holds in one direction. The translation is interpretable wherever the
source is, and the converse fails. An answer about the translation answers the
source through `Answer.ofLawRefines` (`RePPL.Inference.Core.Law`). Reverse mode reaches the
translation through `RePPL.Inference.ADEV.Defun`.
-/
