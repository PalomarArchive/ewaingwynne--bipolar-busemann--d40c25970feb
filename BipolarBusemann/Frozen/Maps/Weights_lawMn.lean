/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_nu
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Maps.instMeasurableSpaceMnlr
public import BipolarBusemann.Frozen.Maps.weight
public import BipolarBusemann.Frozen.Maps.Weights_massMn

/-!
# `Weights.lawMn`: The law of the random `Ω`-weighted bipolar-oriented planar map `M_n` of size `n` with ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def Weights.lawMn (W : Weights) (n ℓ r : ℕ) : Measure (Mnlr n ℓ r) :=
  (W.massMn n ℓ r)⁻¹ • Measure.sum fun m => (weight W.ω m : ℝ≥0∞) • Measure.dirac m

end BipolarBusemann

end

end
