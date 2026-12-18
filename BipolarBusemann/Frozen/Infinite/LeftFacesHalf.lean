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
public import BipolarBusemann.Frozen.Infinite.FaceAdjHalf

/-!
# `LeftFacesHalf`: The faces of the half-plane map `M_{0,∞}` strictly on the left of the infinite path from ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def LeftFacesHalf (ζ : ℕ → Step) (P : Set ℕ) : Set ℕ :=
  {f | ∃ e ∈ P, ∃ f₀, faceSideHalf ζ e false = some f₀ ∧
    Relation.ReflTransGen (fun x y => FaceAdjHalf ζ P x y ∨ FaceAdjHalf ζ P y x) f₀ f}

end BipolarBusemann

end

end
