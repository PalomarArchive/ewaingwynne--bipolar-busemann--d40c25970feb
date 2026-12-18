/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable

/-!
# `evLimBot`: The eventual value of a family `g a`, `a → -∞`, of optional values
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def evLimBot {α : Type*} (g : ℤ → Option α) : Option α := by
  classical
  exact if h : ∃ c, ∀ᶠ a in Filter.atBot, g a = some c then some h.choose else none

end BipolarBusemann

end

end
