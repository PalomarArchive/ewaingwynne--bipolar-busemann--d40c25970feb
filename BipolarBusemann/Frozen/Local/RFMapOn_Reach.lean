/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Infinite.stageN
public import BipolarBusemann.Frozen.Local.RFMapOn

/-!
# `RFMapOn.Reach`: The darts of the rotation orbits
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def RFMapOn.Reach {D : Type} [Fintype D] [DecidableEq D] (A : RFMapOn D) : ℕ → Set D
  | 0 => {d | A.rot.SameCycle A.root d}
  | r + 1 => A.Reach r ∪ {d | ∃ e ∈ A.Reach r, A.rot.SameCycle (A.edgeInv e) d}

end BipolarBusemann

end

end
