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
public import BipolarBusemann.Frozen.Infinite.lamId

/-!
# `edgeTime`: The index `i ≤ k` with `lamId ζ i = e`, i.e
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def edgeTime (ζ : ℕ → Step) (k e : ℕ) : Option ℕ :=
  (List.range (k + 1)).find? fun i => lamId ζ i == e

end BipolarBusemann

end

end
