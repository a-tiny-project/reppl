module

public import RePPL.Ch.Syntax.Declared.ConstructorName
public import RePPL.Ch.Syntax.Type
public import RePPL.Ch.Syntax.Type.Glyph
public meta import Lean.Elab.Command
public meta import RePPL.Ch.Syntax.Declared.Store
public meta import RePPL.Ch.Syntax.Type.Glyph
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.NotationExtra
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.NotationExtra
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.DocString.Links
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.DocString.Links
import all Lean.Elab.Command
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Command
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false


namespace RePPL.Ch.Syntax.Declared.Command.Declared

open Lean Elab Command Term Meta

syntax chDataBinder := "(" ident+ " : " term ")"
syntax chDataAlternative := atomic((docComment)? "| ") ident " : " withPosition(term)
syntax chDataSort := (docComment)? ident chDataBinder* " where" chDataAlternative*

/-- `ch data S (α : Ty) where | c : τ₁ → … → S α` declares a recursive Church
type. Each argument is a child when it is a sort of the block applied to the
block's parameters, and a field otherwise. -/
syntax (name := chData) (docComment)? "ch " &"data " chDataSort : command

/-- Mutually recursive declarations, which share their parameters. -/
syntax (name := chDataMutual) "ch " &"data " "mutual " chDataSort+ "end" : command

/-- One sort of a block as written. -/
meta structure Written where
  doc : Option (TSyntax ``Parser.Command.docComment)
  name : Ident
  binders : Array Syntax
  alternatives : Array (Option (TSyntax ``Parser.Command.docComment) × Ident × Syntax)
  deriving Inhabited

meta def documentation (stx : Syntax) : Option (TSyntax ``Parser.Command.docComment) :=
  stx.getOptional?.map (⟨·⟩)

meta def written (stx : Syntax) (doc : Option (TSyntax ``Parser.Command.docComment) := none) :
    Written :=
  { doc := (documentation stx[0]).orElse fun _ => doc,
    name := ⟨stx[1]⟩,
    binders := stx[2].getArgs,
    alternatives := stx[4].getArgs.map fun alternative =>
      (documentation alternative[0], ⟨alternative[2]⟩, alternative[4]) }

meta def parameterNames (binders : Array Syntax) : Array Name :=
  binders.flatMap fun binder => binder[1].getArgs.map (·.getId)

/-- The arguments and result of a constructor's type, split at its arrows. -/
meta partial def arrows (stx : Syntax) : Array Syntax × Syntax :=
  match stx with
  | `($argument → $rest) =>
      let (arguments, result) := arrows rest
      (#[argument] ++ arguments, result)
  | `(($inner)) =>
      match inner with
      | `($_ → $_) => arrows inner
      | _ => (#[], stx)
  | _ => (#[], stx)

meta partial def unparenthesized (stx : Syntax) : Syntax :=
  match stx with
  | `(($inner)) => unparenthesized inner
  | _ => stx

/-- The sort of the block an identifier names, written as Lean resolves it in
the block's namespace: its name, or a qualification of it by the tail of the
namespace, or from `_root_`. -/
meta def sortNamed? (sorts : Array Name) (namespace_ : Name) (stx : Syntax) : Option Nat :=
  let name := stx.getId.eraseMacroScopes
  if !stx.isIdent || name.isAnonymous then none
  else
    sorts.findIdx? fun sort =>
      let full := namespace_ ++ sort
      if (`_root_).isPrefixOf name then name.replacePrefix `_root_ .anonymous == full
      else name.isSuffixOf full

/-- The sort a written type names with the block's parameters, if it is one. -/
meta def occurrence? (sorts : Array Name) (namespace_ : Name) (parameters : Array Name)
    (stx : Syntax) : Except String (Option Nat) := do
  let stx := unparenthesized stx
  let (head, arguments) :=
    if stx.getKind == ``Parser.Term.app then (stx[0], stx[1].getArgs) else (stx, #[])
  let some sort := sortNamed? sorts namespace_ head | return none
  let given := arguments.map fun argument =>
    let argument := unparenthesized argument
    if argument.isIdent then argument.getId.eraseMacroScopes else .anonymous
  unless given == parameters do
    throw s!"`{sorts[sort]!}` recurs at its own parameters only, as `{sorts[sort]!}{
      String.join (parameters.toList.map fun name => s!" {name}")}`. A recursive occurrence \
      at other arguments is non-uniform recursion, which a declaration does not have."
  return some sort

meta partial def mentions (sorts : Array Name) (namespace_ : Name) (stx : Syntax) : Option Name :=
  match stx with
  | .ident _ _ name _ => (sortNamed? sorts namespace_ stx).map fun _ => name.eraseMacroScopes
  | .node _ _ arguments => arguments.findSome? (mentions sorts namespace_)
  | _ => none

/-- The argument kinds of one constructor and the field types it writes. -/
meta def classify (sorts : Array Name) (parameters : Array Name) (sort : Nat) (name : Ident)
    (type : Syntax) : CommandElabM (Array (Option Nat) × Array Syntax) := do
  let namespace_ ← getCurrNamespace
  let (arguments, result) := arrows type
  match occurrence? sorts namespace_ parameters result with
  | .ok (some target) =>
      unless target == sort do
        throwErrorAt result "`{name.getId}` is a constructor of `{sorts[sort]!}`, so its type ends \
        in `{sorts[sort]!}`, not `{sorts[target]!}`"
  | .ok none =>
      throwErrorAt result "`{name.getId}` is a constructor of `{sorts[sort]!}`, so its type ends \
      in `{sorts[sort]!}` at the declaration's parameters"
  | .error message => throwErrorAt result message
  let mut kinds := #[]
  let mut fields := #[]
  for argument in arguments do
    match occurrence? sorts namespace_ parameters argument with
    | .ok (some child) => kinds := kinds.push (some child)
    | .error message => throwErrorAt argument message
    | .ok none =>
        if let some named := mentions sorts namespace_ argument then
          throwErrorAt argument "`{named}` occurs inside this field. A field holds no sort of its \
          own declaration: a child is the sort itself at the declaration's parameters, and \
          recursion through another type is a mutual declaration."
        kinds := kinds.push none
        fields := fields.push argument
  return (kinds, fields)

meta def natList (values : Array Nat) : CommandElabM Term := do
  let entries : Array Term := values.map fun value => Syntax.mkNumLit (toString value)
  `([$entries,*])

meta def productOf (types : Array Syntax) : CommandElabM Term := do
  let read (type : Syntax) : Term :=
    ⟨mkNode ``RePPL.Ch.Syntax.Type.Glyph.tyTerm #[mkAtom "ty% ", type]⟩
  match types.back? with
  | none => `(RePPL.Ch.Syntax.Type.Ty.unit)
  | some last =>
      types.pop.foldrM (fun type right => `(RePPL.Ch.Syntax.Type.Ty.product $(read type) $right))
        (read last)

meta def elabBlock (sorts : Array Written) : CommandElabM Unit := do
  let first := sorts[0]!
  let names := sorts.map (·.name.getId.eraseMacroScopes)
  for sort in sorts do
    unless sort.binders.size == first.binders.size &&
        (sort.binders.zip first.binders).all fun (binder, other) => binder.structEq other do
      throwErrorAt sort.name "the sorts of a mutual declaration share their parameters: \
        `{sort.name.getId}` declares other parameters than `{first.name.getId}`"
    if sort.alternatives.isEmpty then
      throwErrorAt sort.name "`{sort.name.getId}` has no constructor, so it has no values"
    if names.count sort.name.getId.eraseMacroScopes > 1 then
      throwErrorAt sort.name "`{sort.name.getId}` is declared twice in this block"
  let parameters := parameterNames first.binders
  for binder in first.binders do
    for parameter in binder[1].getArgs do
      let spelled ← try
          let read ← liftMacroM (Type.Glyph.typeSyntax parameter)
          pure (read.raw.getKind == ``Type.Glyph.tyLocal ||
            !(read.raw.isIdent && read.raw.getId == parameter.getId))
        catch _ => pure true
      if spelled then
        throwErrorAt parameter "`{parameter.getId}` spells a type, so a constructor's type would \
          read that type where it names this parameter. Name the parameter otherwise."
  let env ← getEnv
  let namespace_ ← getCurrNamespace
  let namespace_ := if !env.header.isModule || (← getScope).isPublic then namespace_
    else mkPrivateName env namespace_
  let mut constructors : Array (Array Store.Constructor) := #[]
  let mut written : Array (Array (Array Syntax)) := #[]
  for (sort, position) in sorts.zipIdx do
    let mut seen : Array Name := #[]
    let mut kinds := #[]
    let mut fields := #[]
    for (_, name, type) in sort.alternatives do
      if seen.contains name.getId then
        throwErrorAt name "`{sort.name.getId}` already has a constructor `{name.getId}`"
      seen := seen.push name.getId
      let (arguments, types) ← classify names parameters position name type
      kinds := kinds.push
        { name := namespace_ ++ sort.name.getId ++ name.getId, sort := position,
          index := kinds.size, arguments }
      fields := fields.push types
    constructors := constructors.push kinds
    written := written.push fields
  let base := first.name.getId
  let childrenName := mkIdent (base ++ `children)
  let fieldsName := mkIdent (base ++ `fields)
  let binders : Array (TSyntax ``Parser.Term.bracketedBinder) ← first.binders.mapM fun binder =>
    `(bracketedBinder| ($(binder[1].getArgs.map (⟨·⟩)):ident* : $(⟨binder[3]⟩)))
  let arguments : Array Term := parameters.map fun name => ⟨(mkIdent name).raw⟩
  let mut sortTerms : Array Term := #[]
  for kinds in constructors do
    let mut entries : Array Term := #[]
    for constructor in kinds do
      entries := entries.push (← natList constructor.children)
    sortTerms := sortTerms.push (← `([$entries,*]))
  elabCommand (← `(abbrev $childrenName : RePPL.Ch.Syntax.Type.Children := [$sortTerms,*]))
  let mut fieldsTerm ← `(RePPL.Ch.Syntax.Type.Fields.nil)
  for fields in written.reverse do
    let mut listTerm ← `(RePPL.Ch.Syntax.Type.FieldList.nil)
    for types in fields.reverse do
      listTerm ← `(RePPL.Ch.Syntax.Type.FieldList.cons $(← productOf types) $listTerm)
    fieldsTerm ← `(RePPL.Ch.Syntax.Type.Fields.cons $listTerm $fieldsTerm)
  elabCommand
    (← `(abbrev $fieldsName $binders* : RePPL.Ch.Syntax.Type.Fields $childrenName := $fieldsTerm))
  for (sort, position) in sorts.zipIdx do
    let index := Syntax.mkNumLit (toString position)
    let doc? := sort.doc
    elabCommand (← `($[$doc?:docComment]? abbrev $(sort.name) $binders* : RePPL.Ch.Syntax.Type.Ty :=
      RePPL.Ch.Syntax.Type.Ty.data $childrenName ($fieldsName $arguments*) $index))
    for ((doc, name, _), constructor) in sort.alternatives.zip constructors[position]! do
      let constant := mkIdent (sort.name.getId ++ name.getId)
      let indexTerm := Syntax.mkNumLit (toString constructor.index)
      elabCommand
        (← `($[$doc:docComment]? def $constant : RePPL.Ch.Syntax.Declared.Command.ConstructorName :=
          ⟨$index, $indexTerm⟩))
  modifyEnv fun env =>
    Store.blocks.addEntry env
      { name := namespace_ ++ base,
        parameters := parameters.size,
        children := namespace_ ++ base ++ `children,
        fields := namespace_ ++ base ++ `fields,
        sorts := names.map (namespace_ ++ ·),
        constructors }

@[command_elab chData] meta def elabChData : CommandElab :=
  fun stx => elabBlock #[written stx[3] (documentation stx[0])]

@[command_elab chDataMutual] meta def elabChDataMutual : CommandElab :=
  fun stx => elabBlock (stx[3].getArgs.map (written ·))

end RePPL.Ch.Syntax.Declared.Command.Declared

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
