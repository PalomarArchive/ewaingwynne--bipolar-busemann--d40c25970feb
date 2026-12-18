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
public import BipolarBusemann.Frozen.Infinite.stageN
public import BipolarBusemann.Frozen.Infinite.descTime

/-!
# `ladderT`: The strict descending ladder times `T_k`, `k ≥ 0`, of the first coordinate `L` of `ζ`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def ladderT (ζ : ℕ → Step) : ℕ → Option ℕ
  | 0 => some 0
  | k + 1 => (ladderT ζ k).bind (descTime ζ)

end BipolarBusemann

end

end
