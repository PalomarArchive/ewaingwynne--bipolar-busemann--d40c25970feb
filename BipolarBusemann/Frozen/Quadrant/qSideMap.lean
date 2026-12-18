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
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.SideEdgesHalf
public import BipolarBusemann.Frozen.Local.LocalMap
public import BipolarBusemann.Frozen.Local.ballOfSub
public import BipolarBusemann.Frozen.Quadrant.qGeod

/-!
# `qSideMap`: The submap `M̊^{L,q}_{x_k,∞}`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def qSideMap (left : Bool) (X : XDPKind) (side : Bool) (ζ : ℕ → Step) (k : ℤ) : Option LocalMap :=
  (qGeod left X ζ k).bind fun p => ballOfSub ζ (SideEdgesHalf ζ (Set.range p) side) ∅ (p 0)

end BipolarBusemann

end

end
