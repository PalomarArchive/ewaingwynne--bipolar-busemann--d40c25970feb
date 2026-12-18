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
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Infinite.rightPathPlane
import BipolarBusemann.Internal.Anchors.lemma_2_15_right

/-!
# `lemma_2_15_right`: Lemma 2.15, rightmost case
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

theorem lemma_2_15_right (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ p q : ℤ × Bool,
      (∀ n : ℕ, (rightPathPlane ξ n p).isSome) ∧ (∀ n : ℕ, (rightPathPlane ξ n q).isSome) ∧
      ∃ s t : ℕ, ∀ n : ℕ, rightPathPlane ξ (s + n) p = rightPathPlane ξ (t + n) q :=

  by exact BipolarBusemann.Internal.lemma_2_15_right W

end BipolarBusemann

end

end
