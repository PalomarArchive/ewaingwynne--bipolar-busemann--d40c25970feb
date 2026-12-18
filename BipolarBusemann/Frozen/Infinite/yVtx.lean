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
public import BipolarBusemann.Frozen.Infinite.leftVtxHalf

/-!
# `yVtx`: The vertices `y_k`, `k ∈ ℤ≥0`, of the leftmost directed path `β_0^V` in `M_{0,∞}` from ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def yVtx (ζ : ℕ → Step) (k : ℕ) : Option ℕ := leftVtxHalf ζ (endId ζ 0 false) k

end BipolarBusemann

end

end
