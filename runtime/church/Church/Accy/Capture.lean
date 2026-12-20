import Church.Native
import RePPL.Execution.Accy.Region
import RePPL.Choir.Lower.Fusion.Default

set_option autoImplicit false

namespace Church.Accy

open RePPL.Ch RePPL.Ch.Syntax.Type RePPL.Execution.Accy RePPL.Execution.Accy.Region

structure Capture (ty : Ty) where
  private mk ::
  codec : Codec ty
  lanes : Ty.Words
  segment : ByteArray
  value : ty.Native
  decoded : ty.decodeCarried lanes.bytes segment none lanes.atoms = .ok value

def Capture.freeze {ty : Ty} (codec : Codec ty) (value : ty.Native) :
    Except String (Capture ty) := do
  let (lanes, segment) ← ty.encodeCarried value none
  match decoded : ty.decodeCarried lanes.bytes segment none lanes.atoms with
  | .error reason => throw reason
  | .ok value => return ⟨codec, lanes, segment, value, decoded⟩

def Capture.bind {captures argument result : Ty} (region : Region captures argument result)
    (value : captures.Native) : Except String (Capture captures) :=
  Capture.freeze region.captureCodec value

theorem Capture.observed {ty : Ty} (capture : Capture ty) :
    ty.decodeCarried capture.lanes.bytes capture.segment none capture.lanes.atoms =
      .ok capture.value :=
  capture.decoded

end Church.Accy
