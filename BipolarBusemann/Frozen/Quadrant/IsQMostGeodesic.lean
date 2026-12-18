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
public import BipolarBusemann.Frozen.Infinite.rightPathEdgesHalf
public import BipolarBusemann.Frozen.Infinite.leftPathEdgesHalf
public import BipolarBusemann.Frozen.Infinite.BetweenEdgesHalf
public import BipolarBusemann.Frozen.Quadrant.IsInfGeodesic

/-!
# `IsQMostGeodesic`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def IsQMostGeodesic (left : Bool) (X : XDPKind) (ζ : ℕ → Step) (x : ℕ) (p : ℕ → ℕ) : Prop :=
  IsInfGeodesic X ζ x p ∧ ∀ p', IsInfGeodesic X ζ x p' → ∀ i, p' i ∈
    BetweenEdgesHalf ζ (Set.range p) (if left then rightPathEdgesHalf ζ x else leftPathEdgesHalf ζ x) (!left)

end BipolarBusemann

end

end
