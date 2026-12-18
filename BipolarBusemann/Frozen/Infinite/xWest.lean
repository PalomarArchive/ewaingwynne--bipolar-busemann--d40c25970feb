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
public import BipolarBusemann.Frozen.Infinite.westVtx
public import BipolarBusemann.Frozen.Infinite.WestOut

/-!
# `xWest`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def xWest (ζ : ℕ → Step) (i : ℕ) : Option ℕ := by
  classical
  exact if h : ∃ t, WestOut ζ t ∧ Nat.count (WestOut ζ) t = i then westVtx ζ h.choose else none

end BipolarBusemann

end

end
