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
public import BipolarBusemann.Frozen.Maps.MapWM
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.edgeEnd
public import BipolarBusemann.Frozen.Infinite.BetweenFacesHalf
public import BipolarBusemann.Frozen.Infinite.leftPathEdgesHalf
public import BipolarBusemann.Frozen.Quadrant.coalescence_opt
public import BipolarBusemann.Frozen.Quadrant.sliceMap
public import BipolarBusemann.Frozen.Quadrant.qGeodY

/-!
# `sliceH`: The q-most XDP geodesic slice `H^q_k`, `k ≥ 1`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def sliceH (left : Bool) (X : XDPKind) (ζ : ℕ → Step) (k : ℕ) : Option MapWM :=
  if 1 ≤ k then
    (qGeodY left X ζ (k - 1)).bind fun p => (qGeodY left X ζ k).bind fun q => (coalescence? p q).bind fun θ =>
      sliceMap ζ p q θ
        ({f | ∃ x, edgeEnd ζ (p 0) false = some x ∧ f ∈ BetweenFacesHalf ζ (Set.range p) (leftPathEdgesHalf ζ x) true} ∩
         {f | ∃ x, edgeEnd ζ (q 0) false = some x ∧ f ∉ BetweenFacesHalf ζ (Set.range q) (leftPathEdgesHalf ζ x) true})
        (2 * p 0 + 1)
  else none

end BipolarBusemann

end

end
