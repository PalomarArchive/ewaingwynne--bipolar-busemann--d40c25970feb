/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Infinite.endId
public import BipolarBusemann.Frozen.Infinite.leftOutHalf
public import BipolarBusemann.Frozen.Infinite.SideEdgesHalf
public import BipolarBusemann.Frozen.Local.LocalMap
public import BipolarBusemann.Frozen.Local.ballOfSub
public import BipolarBusemann.Frozen.Quadrant.betaEdgesHalf

/-!
# `hatMap'`: The complementary map `M̂'_{n,∞}` of `M_{n,∞}`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def hatMap' (ζ : ℕ → Step) : Option LocalMap :=
  (leftOutHalf ζ (endId ζ 0 false)).bind fun e0 =>
    ballOfSub ζ (SideEdgesHalf ζ (betaEdgesHalf ζ) true) (betaEdgesHalf ζ) e0

end BipolarBusemann

end

end
