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

/-- Virtual orthographic camera for visualizing 3D trajectories, latent
positions, or viewing rays inside a 2D `Plot`, controlled by horizontal
`azimuth` and vertical `elevation` angles in radians with `+z` pointing up.

**Obligations.** `azimuth` and `elevation` must be finite angles in radians.

**Surface spelling.** `let cam : Camera3D := {}` or
`let cam : Camera3D := { azimuth := 0.65, elevation := 0.46 }`. -/
@[api execution]
structure Camera3D where
  azimuth : Float := 0.65
  elevation : Float := 0.46
  deriving Inhabited, Repr

/-- Project a 3D scene point `(x, y, z)` onto its 2D plotting coordinates
`(sx, sy)` as seen through orthographic camera `cam`.

**Obligations.** All three input coordinates and the camera angles must be
finite `Float` values.

**Surface spelling.** `cam.project (x, y, z)`. -/
@[api execution]
def Camera3D.project (cam : Camera3D) (point : Float × Float × Float) : Float × Float :=
  let (x, y, z) := point
  let ca := Float.cos cam.azimuth
  let sa := Float.sin cam.azimuth
  let ce := Float.cos cam.elevation
  let se := Float.sin cam.elevation
  (ca * x - sa * y, -se * (sa * x + ca * y) + ce * z)

/-- Draw a subtle horizontal reference floor grid at elevation `zFloor` under
camera `cam` to give 3D scatter plots and trajectories clear depth and spatial
orientation.

Spans `xRange` by `yRange` with `steps` subdivisions per axis (clamped to at
least `1`), returning plot layers styled with `color` and `opacity`.

**Obligations.** `xRange` and `yRange` must have finite endpoints and `opacity`
must lie in `[0, 1]`.

**Surface spelling.** `cam.gridLayers (-4, 4) (-4, 4) (zFloor := -2)`. -/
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

/-- Reconstruct the 3D point at depth `tau` along the viewing ray consistent
with a 2D linear camera observation `(u, v)`, for visualizing the line of
possible 3D locations that explain a single image measurement.

Computes the minimum-norm point solving `rowU · p = u` and `rowV · p = v` in
the span of `(rowU, rowV)`, then steps by `tau` along the unit cross product
`rowU × rowV`.

**Obligations.** `rowU`, `rowV`, `u`, `v`, and `tau` must be finite `Float`
values, with `rowU` and `rowV` linearly independent. Degenerate parallel rows
return `(0, 0, 0)`.

**Surface spelling.** `viewingRayPoint rowU rowV u v tau`. -/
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

/-- Visualize a set of 2D camera measurements as dashed 3D viewing-ray segments
projected through display camera `cam`, showing where rays from multiple
viewpoints intersect around a latent 3D object.

Maps each observation `((rowU, rowV), (u, v))` to a segment spanning ray depths
`[tauMin, tauMax]` using `viewingRayPoint` and `cam.project`.

**Obligations.** `tauMin`, `tauMax`, every projection row vector, and every
`(u, v)` reading must be finite, with linearly independent `(rowU, rowV)` pairs
and `opacity` in `[0, 1]`.

**Surface spelling.**
`cam.rayLayer rays (-2.5) 2.5 .orange "3D viewing rays"`. -/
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
