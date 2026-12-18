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
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.Infinite.evLim
public import BipolarBusemann.Frozen.Infinite.stage
public import BipolarBusemann.Frozen.Infinite.planeEdgeTime

/-!
# `urTimes`: The upper-right boundary `∂^R M_{a,a+k}`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def urTimes (ξ : ℤ → Step) (a : ℤ) (k : ℕ) : Set ℤ :=
  {t | ∃ e ∈ (stage ξ a k).UR, evLim (fun k' => planeEdgeTime ξ a k' e) = some t}

end BipolarBusemann

end

end
