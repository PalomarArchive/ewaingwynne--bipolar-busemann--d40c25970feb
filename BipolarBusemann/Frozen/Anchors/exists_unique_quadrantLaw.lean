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
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Quadrant.IsQuadrantLaw
import BipolarBusemann.Internal.Anchors.exists_unique_quadrantLaw

/-!
# `exists_unique_quadrantLaw`
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

theorem exists_unique_quadrantLaw (W : Weights) (x : ℕ) :
    ∃! μ : Measure (ℕ → Step), IsProbabilityMeasure μ ∧ IsQuadrantLaw W x μ :=

  by exact BipolarBusemann.Internal.exists_unique_quadrantLaw W x

end BipolarBusemann

end

end
