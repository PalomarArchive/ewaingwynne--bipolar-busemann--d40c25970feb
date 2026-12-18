/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Maps.IsSourceV
public import BipolarBusemann.Frozen.Maps.IsSinkV
public import BipolarBusemann.Frozen.Maps.IsBipolar

/-!
# `IsBead`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def IsBead {N : ℕ} (M : DirectedMapWithMissing (Fin N)) : Prop :=
  IsBipolar M ∧ ∀ v : MapVertex M,
    (∃ d ∈ M.ulDarts, dartTailVertex M d = v ∨ dartHeadVertex M d = v) →
    (∃ d ∈ M.lrDarts, dartTailVertex M d = v ∨ dartHeadVertex M d = v) →
    IsSourceV M v ∨ IsSinkV M v

end BipolarBusemann

end

end
