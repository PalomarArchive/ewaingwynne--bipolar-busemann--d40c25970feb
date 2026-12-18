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
public import BipolarBusemann.Frozen.Geodesic.IsXDPGeodesic
public import BipolarBusemann.Frozen.Geodesic.SideDarts

/-!
# `IsLeftmostGeodesic`: The leftmost XDP geodesic from the source to the sink of `M`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def IsLeftmostGeodesic {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (X : XDPKind) (P : List (Fin N)) : Prop :=
  IsXDPGeodesic M X P ∧ ∀ Q, IsXDPGeodesic M X Q → ∀ d ∈ Q, d ∈ SideDarts M P false

end BipolarBusemann

end

end
