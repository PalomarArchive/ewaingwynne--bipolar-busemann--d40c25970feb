/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Geodesic.XDPKind

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def XDPKind.dist (X : XDPKind) {V : Type*} [Quiver V] (a b : V) : WithBot ℕ∞ :=
  match X with
  | .ldp => DirectedDistances.ldp a b
  | .sdp => ((DirectedDistances.sdp a b : ℕ∞) : WithBot ℕ∞)

end BipolarBusemann

end

end
