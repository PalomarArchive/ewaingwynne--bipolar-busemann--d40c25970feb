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
public import BipolarBusemann.Frozen.Infinite.faceSideHalf
public import BipolarBusemann.Frozen.Infinite.LeftFacesHalf
public import BipolarBusemann.Frozen.Infinite.RightFacesHalf

/-!
# `SideEdgesHalf`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def SideEdgesHalf (ζ : ℕ → Step) (P : Set ℕ) (left : Bool) : Set ℕ :=
  {e | e ∈ P ∨ ∃ f ∈ (if left then LeftFacesHalf ζ P else RightFacesHalf ζ P),
    faceSideHalf ζ e false = some f ∨ faceSideHalf ζ e true = some f}

end BipolarBusemann

end

end
