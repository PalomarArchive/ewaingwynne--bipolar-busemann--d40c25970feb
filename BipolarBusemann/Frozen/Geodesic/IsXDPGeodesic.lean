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
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Geodesic.XDPKind_dist
public import BipolarBusemann.Frozen.Geodesic.IsDartPathFromTo

/-!
# `IsXDPGeodesic`: An XDP geodesic from the source to the sink of a bipolar map
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def IsXDPGeodesic {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (X : XDPKind) (P : List (Fin N)) : Prop :=
  ∃ s t : MapVertex M, IsSourceV M s ∧ IsSinkV M t ∧ IsDartPathFromTo M s t P ∧
    X.dist s t = (((P.length : ℕ) : ℕ∞) : WithBot ℕ∞)

end BipolarBusemann

end

end
