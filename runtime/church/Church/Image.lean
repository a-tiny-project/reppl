import Church.Native
import Probability.Tree.Map

/-! A declaration's tree at the native boundary, as one image.

An image is words: `used`, `root`, then `used` words of node records. A record
is the layout `runtime/native/src/data/layout.zig` states: a tag word, the constructor's
index across the whole `sorts(…)` list, so the tag alone names the sort; the
field's lanes; and one word per child, the offset of that child's tag word,
counted from the first node word. Every child sits below its parent.

`write` lays a tree out in postorder, one record per occurrence, so a tree is
written with no sharing. `read` takes what native Choir's egress may also give,
a child two parents share. It is one forward pass with no recursion: each record
names its own sort and width, and each child is looked up among the records
already read, so a deep or heavily shared image costs one step per record. It
refuses an image holding a word no record covers or a record nothing reaches.

A field that holds a declaration is one lane, the offset of a record of its
sort below the record that holds it. The image's tags are numbered across the
closure of the tree's type (`Nodes.closure`): its own declaration first, then
each declaration its fields reach, in the order a walk first reaches them.
`write` places a field's trees before its record's children, and `read` reads a
field's lane against the records already read. `write` walks the tree, so its
stack grows with the tree's depth. Calling a program with an image is the ffi's, and `codable`
still refuses a declaration at `encode` and `decode`. -/

set_option autoImplicit false

namespace Church.Image

open RePPL

open RePPL.Ch RePPL.Ch.Syntax.Type

/-- A declaration's tree as it crosses. -/
abbrev Tree {children : Children} (fields : Fields children) (sort : Nat) : Type :=
  Ty.Native (.data children fields sort)

open Church.Native.Nodes

def write {children : Children} (fields : Fields children) {sort : Nat} (tree : Tree fields sort)
    (limit : Nat) (atoms : Native.Atoms := .empty) : Except String Ty.Words := do
  carriable (.data children fields sort)
  let table := closure (.data children fields sort)
  let (out, root) ← Probability.Tree.fold (Result := fun _ => Step)
    (writeLayer limit 0 fields (Fields.placeAt table limit fields)) tree ⟨.empty, atoms⟩
  let header := Ty.pushWord (Ty.pushWord .empty (wordsOf out).toUInt64) root.toUInt64
  pure { out with bytes := header ++ out.bytes }

def read {children : Children} (fields : Fields children) (sort : Nat) (bytes : ByteArray)
    (limit : Nat) (atoms : Native.Atoms := .empty) : Except String (Tree fields sort) := do
  carriable (.data children fields sort)
  unless 16 ≤ bytes.size do throw s!"{bytes.size} bytes hold no image's two header words"
  let used := (Ty.readWord bytes 0).toNat
  let root := (Ty.readWord bytes 8).toNat
  unless used ≤ limit do throw s!"an image of {used} words is past the input bound {limit}"
  unless bytes.size == byteOf 2 used do
    throw s!"{bytes.size} bytes are not an image of {used} words"
  let table := closure (.data children fields sort)
  let memo ← readRecords table atoms bytes 2 used used 0 (Array.replicate used none)
  let some tree := memo.at? root (.data children fields sort)
    | throw s!"the root at {root} is no record of sort {sort}"
  if let some offset := unreached table bytes 2 used memo [root] then
    throw s!"the record at {offset} is reached by nothing"
  pure tree

/-- Call `program` once and read its answer's tree through `Program.complete`:
`none` when the arena ran out, and a refusal when the answer can't be read, which
is never `none`. It also answers the buffers for the next call. -/
def answer {s : Choir.Dialect.Signature} (program : Native.Program s) {children : Children}
    (fields : Fields children) (sort : Nat) (arguments words workspace : ByteArray) :
    IO (Option (Tree fields sort) × ByteArray × ByteArray) := do
  let (completed, words, workspace) ← program.complete (.data children fields sort) .rounded
    arguments words workspace
  match completed with
  | .missing => pure (none, words, workspace)
  | .held image =>
      let tree ← IO.ofExcept (read fields sort image (image.size / 8) program.atoms)
      pure (some tree, words, workspace)
  | .unobserved why => throw why

end Church.Image
