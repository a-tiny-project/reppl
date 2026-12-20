module

public import RePPL.Graphics.Grammar
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! Pure orthographic 3D camera projection and scene-backdrop helpers built on
the declarative 2D figure grammar. -/

set_option autoImplicit false

namespace RePPL.Graphics

open Grammar

/-- An orthographic camera with the positive `z` axis pointing up. Give its
azimuth and elevation as finite angles in radians. -/
@[api execution]
structure Camera3D where
  azimuth : Float := 0.65
  elevation : Float := 0.46
  deriving Inhabited, Repr

/-- The two coordinates at which `cam` projects the point `(x, y, z)`. All
three coordinates must be finite. -/
@[api execution]
def Camera3D.project (cam : Camera3D) (point : Float × Float × Float) : Float × Float :=
  let (x, y, z) := point
  let ca := Float.cos cam.azimuth
  let sa := Float.sin cam.azimuth
  let ce := Float.cos cam.elevation
  let se := Float.sin cam.elevation
  (ca * x - sa * y, -se * (sa * x + ca * y) + ce * z)

/-- Project a grid in the plane `z = zFloor`. For example, `cam.gridLayers
(-4, 4) (-4, 4) (zFloor := -2)` gives us a floor under a trajectory. We divide
each range into `max steps 1` intervals. Supply finite endpoints and an
opacity in `[0, 1]`. -/
@[api execution]
def Camera3D.gridLayers (cam : Camera3D) (xRange yRange : Float × Float)
    (zFloor : Float := 0) (steps : Nat := 4) (color : Color := .gray)
    (opacity : Float := 0.25) : Array Layer := Id.run do
  let n := max steps 1
  let xs := grid xRange.1 xRange.2 n
  let ys := grid yRange.1 yRange.2 n
  let mut segments : Array ((Float × Float) × (Float × Float)) := #[]
  for x in xs do
    segments := segments.push
      (cam.project (x, yRange.1, zFloor), cam.project (x, yRange.2, zFloor))
  for y in ys do
    segments := segments.push
      (cam.project (xRange.1, y, zFloor), cam.project (xRange.2, y, zFloor))
  return #[Layer.from segments
    { x := fun seg => .number seg.1.1,
      y := fun seg => .number seg.1.2,
      x2 := fun seg => some (.number seg.2.1),
      y2 := fun seg => some (.number seg.2.2) }
    (.rule 1) color "" opacity]

/-- Which points in space could have given rise to the observation `(u, v)`?
For a linear camera with independent rows `rowU` and `rowV`, the solutions of
`rowU · p = u` and `rowV · p = v` form a line.

At `tau = 0` we return the point on this line closest to the origin.
Increasing `tau` moves the point at unit speed in the direction of `rowU ×
rowV`. Supply finite inputs. We return the origin when the Gram determinant or
the length of the cross product is too small to compute the line reliably. -/
@[api execution]
def viewingRayPoint (rowU rowV : Float × Float × Float) (u v tau : Float) :
    Float × Float × Float :=
  let (ux, uy, uz) := rowU
  let (vx, vy, vz) := rowV
  let uu := ux * ux + uy * uy + uz * uz
  let uv := ux * vx + uy * vy + uz * vz
  let vv := vx * vx + vy * vy + vz * vz
  let det := uu * vv - uv * uv
  let dx := uy * vz - uz * vy
  let dy := uz * vx - ux * vz
  let dz := ux * vy - uy * vx
  let dNorm := Float.sqrt (dx * dx + dy * dy + dz * dz)
  if det.abs < 1e-18 || dNorm < 1e-12 then (0, 0, 0)
  else
    let alpha := (vv * u - uv * v) / det
    let beta := (uu * v - uv * u) / det
    let px := alpha * ux + beta * vx + tau * (dx / dNorm)
    let py := alpha * uy + beta * vy + tau * (dy / dNorm)
    let pz := alpha * uz + beta * vz + tau * (dz / dNorm)
    (px, py, pz)

/-- Draw the viewing lines for a collection of observations. Each pair
`((rowU, rowV), (u, v))` determines a line in space. We use `viewingRayPoint`
to find its endpoints at `tauMin` and `tauMax` and project that segment with
`cam`.

Use independent rows for each observing camera, finite coordinates and depths,
and an opacity in `[0, 1]`. -/
@[api execution]
def Camera3D.rayLayer (cam : Camera3D)
    (rays : Array (((Float × Float × Float) × (Float × Float × Float)) × (Float × Float)))
    (tauMin tauMax : Float) (color : Color := .orange) (legend : String := "")
    (opacity : Float := 0.65) (dash : Array Float := #[4, 3]) : Layer :=
  let segments := rays.mapIdx fun idx ray =>
    let ((rowU, rowV), (u, v)) := ray
    let p0 := cam.project (viewingRayPoint rowU rowV u v tauMin)
    let p1 := cam.project (viewingRayPoint rowU rowV u v tauMax)
    (idx + 1, p0, p1)
  Layer.from segments
    { x := fun row => .number row.2.1.1,
      y := fun row => .number row.2.1.2,
      x2 := fun row => some (.number row.2.2.1),
      y2 := fun row => some (.number row.2.2.2),
      label := fun _ => "" }
    (.rule 1.6) color legend opacity dash

end RePPL.Graphics

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
