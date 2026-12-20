import ChurchRuntime

set_option autoImplicit false

namespace Church.ArtifactInfo

inductive ArtifactSource where
  | cpu
  | cuda
  | recording
  | metal
  deriving BEq, DecidableEq, Repr

structure ArtifactDevice where
  selectedOrdinal : Int
  handle : Int
  name : ByteArray
  computeMajor : Int
  computeMinor : Int
  deriving BEq

structure _root_.Church.ArtifactInfo where
  queriedHandle : UInt64
  source : ArtifactSource
  backendKind : ByteArray
  backendKindTruncated : Bool
  semanticFingerprint : UInt64
  compiledFingerprint : UInt64
  contentEntriesDigest : ByteArray
  loadedObjectsDigest : ByteArray
  numericProfile : ByteArray
  kernelCount : UInt64
  drawSites : UInt32
  randomProtocol : UInt32
  weightMode : UInt32
  mathTier : UInt32
  entryPreview : Option (ByteArray × Bool)
  device : Option ArtifactDevice
  deriving BEq

private def artifactWord32 (words : Array UInt64) (index : Nat) : Except String UInt64 :=
  if words[index]!.toNat ≤ 4294967295 then pure words[index]!
  else throw "artifact record UInt32 overflow"

private def artifactFlag (words : Array UInt64) (index : Nat) : Except String Bool := do
  match (← artifactWord32 words index).toNat with
  | 0 => return false
  | 1 => return true
  | _ => throw "artifact record presence flag"

private def artifactBytes (bytes : ByteArray) (capacity length : Nat) :
    Except String ByteArray := do
  unless bytes.size == capacity + 1 && length ≤ capacity do
    throw "artifact record byte field length"
  unless bytes[length]! == 0 do throw "artifact record byte field terminator"
  return bytes.extract 0 length

private def artifactSigned32 (word : UInt64) : Int :=
  if word.toNat < 2147483648 then word.toNat else (word.toNat : Int) - 4294967296

def decode (words : Array UInt64) (blobs : Array ByteArray) :
    Except String (Option ArtifactInfo) := do
  unless words.size == 21 && blobs.size == 6 do throw "artifact record field count"
  for index in [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] do
    discard <| artifactWord32 words index
  let present ← artifactFlag words 0
  let source ← match words[1]!.toNat with
    | 0 => pure ArtifactSource.cpu
    | 1 => pure ArtifactSource.cuda
    | 2 => pure ArtifactSource.recording
    | 3 => pure ArtifactSource.metal
    | _ => throw "artifact record unknown backend source"
  unless words[6]! ≤ 2 && words[7]! ≤ 1 && words[8]! ≤ 1 do
    throw "artifact record unknown protocol or numeric option"
  unless blobs[0]!.size == 32 && blobs[1]!.size == 32 do throw "artifact record digest length"
  unless blobs[5]!.size == 77 do throw "artifact numeric descriptor length"
  let kind ← artifactBytes blobs[2]! 64 words[9]!.toNat
  let kindTruncated ← artifactFlag words 10
  let entryPresent ← artifactFlag words 11
  let entry ← artifactBytes blobs[3]! 192 words[12]!.toNat
  let entryTruncated ← artifactFlag words 13
  let devicePresent ← artifactFlag words 14
  let deviceName ← artifactBytes blobs[4]! 255 words[19]!.toNat
  if !present then
    unless ((words.toList.take 20).all (· == 0)) && blobs.all (fun blob => blob.data.all (· == 0)) do
      throw "absent artifact record has data"
    return none
  unless entryPresent == (words[4]! != 0) do throw "artifact record entry/count mismatch"
  unless entryPresent || (words[12]! == 0 && !entryTruncated && blobs[3]!.data.all (· == 0)) do
    throw "absent artifact entry has data"
  unless devicePresent ||
      ([15, 16, 17, 18, 19].all (fun index => words[index]! == 0) &&
        blobs[4]!.data.all (· == 0)) do
    throw "absent artifact device has data"
  unless words[6]! == (if words[5]! == 0 then 2 else 1) do
    throw "artifact record draw protocol mismatch"
  match source with
  | .cpu =>
      unless kind == "cpu".toUTF8 && !kindTruncated && !devicePresent do
        throw "artifact record CPU backend mismatch"
  | .cuda =>
      unless kind == "cuda".toUTF8 && !kindTruncated && devicePresent do
        throw "artifact record CUDA backend mismatch"
  | .recording =>
      unless !devicePresent do throw "artifact record recording backend has physical device"
  | .metal =>
      unless kind == "metal".toUTF8 && !kindTruncated && !devicePresent do
        throw "artifact record Metal backend mismatch"
  let device :=
    if devicePresent then
      some
        { selectedOrdinal := artifactSigned32 words[15]!
          handle := artifactSigned32 words[16]!
          name := deviceName
          computeMajor := artifactSigned32 words[17]!
          computeMinor := artifactSigned32 words[18]! : ArtifactDevice }
    else none
  return some {
    queriedHandle := words[20]!
    source, backendKind := kind, backendKindTruncated := kindTruncated
    semanticFingerprint := words[2]!, compiledFingerprint := words[3]!
    contentEntriesDigest := blobs[0]!, loadedObjectsDigest := blobs[1]!
    numericProfile := blobs[5]!
    kernelCount := words[4]!, drawSites := words[5]!.toUInt32
    randomProtocol := words[6]!.toUInt32, weightMode := words[7]!.toUInt32, mathTier := words[8]!.toUInt32
    entryPreview := if entryPresent then some (entry, entryTruncated) else none
    device }

def artifactInfoHandle (program : ChurchRuntime.ProgramHandle) : IO (Option ArtifactInfo) := do
  let (words, blobs) ← ChurchRuntime.artifactInfoFields program
  match ArtifactInfo.decode words blobs with
  | .ok info => return info
  | .error message => throw (IO.userError message)

end Church.ArtifactInfo
