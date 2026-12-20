module

public import Examples.Studies.Scenes.Objects
public import Examples.Studies.Scenes.Segmentation
public import Examples.Studies.Scenes.Registration
public import Examples.Studies.Scenes.Franchise
public import Examples.Studies.Scenes.Features
public import Examples.Studies.Scenes.Depth
public import Examples.Studies.Scenes.Split
public import Examples.Studies.Scenes.Localization
public import Examples.Studies.Scenes.Readout
meta import RePPL
meta import Examples.Studies.Scenes.Features
meta import Examples.Studies.Scenes.Registration
meta import Examples.Studies.Scenes.Depth
meta import Examples.Studies.Scenes.Split
meta import Examples.Studies.Scenes.Localization
meta import Examples.Studies.Scenes.Readout

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.Scenes

open RePPL RePPL.Ch Readout
open RePPL.Ch.Surface.Derived.ListLaw (denoteDecode)

#deliver countObjects := Objects.count

ch def topRow : List (Point × ℕ) := [((0, 0), 1), ((1, 0), 1)]
ch def ambiguous := countObjects [1/2, 1/2] [1, 1] [1] topRow
ch def resolved := countObjects [1/2, 1/2] [1, 1] [1] (topRow ++ [((0, 1), 0)])

#deliver byLinks := Segmentation.sampler
#deliver byBrightness := Segmentation.informed

ch def neighbors : List (Point × 𝔹) := [((0, 0), true), ((1, 0), true)]
ch def square : List (Point × 𝔹) := neighbors ++ [((0, 1), false), ((1, 1), false)]

ch def adjacent := byLinks 1 1 neighbors
ch def guided := byBrightness 1 1 neighbors
ch def linksOnly := byLinks 1 1 square
ch def usingLight := byBrightness 1 1 square

def oneRegion (xs : Output (.list .nat)) : Bool :=
  let ids := labels xs
  !ids.isEmpty && ids.all (· == 0)

#deliver choosePose := Registration.sampler (n := 2)
#deliver dense := Registration.usingStore (.dense [2] .bool)
#deliver packed := Registration.usingStore (.packed 2)
#deliver sparse := Registration.usingStore (.association [2] .bool)

ch def views (lit : 𝔹) : List (Registration.Pixel 2) :=
  [{fixed := 0, shifted := 0, lit := true},
   {fixed := 1, shifted := 1, lit := false},
   {fixed := 0, shifted := 1, lit := lit}]

ch def automatic := choosePose (1/4) (views true)
ch def asTensor := dense (1/4) (views true)
ch def asWords := packed (1/4) (views true)
ch def asList := sparse (1/4) (views true)

#deliver grouped := Registration.usingStore Registration.buckets

ch def stripes : List (Registration.Pixel 256) :=
  [{fixed := 0, shifted := 0, lit := true},
   {fixed := 9, shifted := 9, lit := false},
   {fixed := 32, shifted := 32, lit := false},
   {fixed := 0, shifted := 9, lit := true},
   {fixed := 0, shifted := 32, lit := true}]

ch def asBuckets := grouped (1/4) stripes

#deliver share := Franchise.sampler

ch def sameImage := share 1 1 [(0, true), (0, true)]
ch def differentImages := share 1 1 [(0, true), (1, true)]

def sameDish (x : Output (.product (.list .nat) (.list .nat))) : Bool :=
  labels x.1 == [0, 0]

#deliver featureSampler := Features.sampler (d := 2)

ch def blank := featureSampler 1 [1, 1] 1 [[0, 0]]

#deliver sampleOwners := Depth.sampler
#deliver inferOwners := Depth.informed

ch def sensor : Depth.Sensor := {last := 1, outlier := 1/5, dropout := 1/2}
ch def front : Depth.Patch := {lo := (0, 0), hi := (1, 1), bin := 0, opacity := 1}
ch def back : Depth.Patch := {lo := (0, 0), hi := (2, 2), bin := 1, opacity := 1}
ch def patches : List (𝕀 × Depth.Patch) := [(1/2, front), (1, back)]
ch def far : Point × Depth.Reading := ((0, 0), some 1)

ch def sampledRay := sampleOwners sensor patches [far]
ch def guidedRay := inferOwners sensor patches [far]
ch def repeatedRay := inferOwners sensor patches [far, far]

def foreground (x : Output (.product (.list Depth.Patch) (.list .bool))) : Bool :=
  (denoteDecode Ch.Exact.Core.base Depth.Patch x.1).any fun p => Nat.beq p.2.2.1 0

#deliver matterSampler := Matter.sampler

ch def blob : Matter.Blob := {x := 0, y := 0, z := 1, width := 1}
ch def camera : Matter.Sensor := {limit := 2, outlier := 0, dropout := 1/2}
ch def prior : Matter.Patch := {blob := blob, shape := 2, rate := 1}
ch def center : Matter.Ray := {x := 0, y := 0, depth := some 1}
ch def surface := matterSampler camera [prior] [center]

ch def twoPoses (left right : ℝ≥0) : Option Localization.Estimate :=
  let west := ({x := -1, y := 0, heading := 0} : Localization.Pose)
  let east := ({x := 3, y := 0, heading := 0} : Localization.Pose)
  Localization.estimate (n := 2) [(west, left), (east, right)]

#deliver tracking := Localization.filter (k := 8) 32
#deliver proposing := Localization.localProposals (k := 8) 32 4

#eval do
  let readings := [
    ("Two objects, two pixels", observe ambiguous (fun (n : Nat) => n == 2)),
    ("Two objects, three pixels", observe resolved (fun (n : Nat) => n == 2)),
    ("One region, neighbors by links", observe adjacent oneRegion),
    ("One region, neighbors by brightness", observe guided oneRegion),
    ("One region, square by links", observe linksOnly oneRegion),
    ("One region, square by brightness", observe usingLight oneRegion),
    ("Shift, default", observe automatic id),
    ("Shift, dense tensor", observe asTensor id),
    ("Shift, packed words", observe asWords id),
    ("Shift, sparse list", observe asList id),
    ("Shift, stripes with nine lists", observe asBuckets id),
    ("Shared dish, same image", observe sameImage sameDish),
    ("Shared dish, different images", observe differentImages sameDish),
    ("Foreground, sampled owner", observe sampledRay foreground),
    ("Foreground, inferred owner", observe guidedRay foreground),
    ("Foreground, two rays", observe repeatedRay foreground),
    ("Any patch, whole", observe Split.one Prod.fst),
    ("Any patch, split", observe Split.two Prod.fst),
    ("First patch, whole", observe Split.one Prod.snd),
    ("First patch, split", observe Split.two Prod.snd)]
  for (question, result) in readings do
    IO.println s!"{question}\n  {← IO.ofExcept result}"

end Examples.Studies.Scenes
