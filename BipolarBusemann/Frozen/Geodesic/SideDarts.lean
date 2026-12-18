/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Geodesic.MapFace
public import BipolarBusemann.Frozen.Geodesic.faceOf
public import BipolarBusemann.Frozen.Geodesic.LeftFaces
public import BipolarBusemann.Frozen.Geodesic.RightFaces

/-!
# `SideDarts`: The darts of the closed left side
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def SideDarts {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (P : List (Fin N)) (left : Bool) : Set (Fin N) :=
  {d | d ∈ P ∨ M.edgeInv d ∈ P ∨
    ∃ q ∈ (if left then LeftFaces M P else RightFaces M P), ∃ d', faceOf M d' = q ∧ (d = d' ∨ d = M.edgeInv d')}

end BipolarBusemann

end

end
