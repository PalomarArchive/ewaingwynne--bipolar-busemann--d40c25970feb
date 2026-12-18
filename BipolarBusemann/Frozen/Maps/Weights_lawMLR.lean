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
public import BipolarBusemann.Frozen.Walk.Weights_c
public import BipolarBusemann.Frozen.Walk.Weights_nu
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Maps.MLR
public import BipolarBusemann.Frozen.Maps.instMeasurableSpaceMLR
public import BipolarBusemann.Frozen.Maps.weight
public import BipolarBusemann.Frozen.Maps.Weights_massMLR

/-!
# `Weights.lawMLR`: The law of the Boltzmann `Ω`-weighted bipolar-oriented planar map `M = M_{ℓ,r}` with `ℓ` ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def Weights.lawMLR (W : Weights) (ℓ r : ℕ) : Measure (MLR ℓ r) :=
  (W.massMLR ℓ r)⁻¹ • Measure.sum fun m : MLR ℓ r => (W.c ^ m.1 * (weight W.ω m.2 : ℝ≥0∞)) • Measure.dirac m

end BipolarBusemann

end

end
