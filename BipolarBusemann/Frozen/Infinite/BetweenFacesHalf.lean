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
# `BetweenFacesHalf`: the faces between an infinite path and a barrier path
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def BetweenFacesHalf (ζ : ℕ → Step) (P B : Set ℕ) (left : Bool) : Set ℕ :=
  {f | ∃ e ∈ P, e ∉ B ∧ ∃ f₀, faceSideHalf ζ e (!left) = some f₀ ∧
    Relation.ReflTransGen (fun x y => FaceAdjHalf ζ (P ∪ B) x y ∨ FaceAdjHalf ζ (P ∪ B) y x) f₀ f}

end BipolarBusemann

end

end
