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
public import BipolarBusemann.Frozen.KMSW.coneEvent
import BipolarBusemann.Internal.Anchors.prop_2_11_exists

/-!
# `prop_2_11_exists`: Proposition 2.11, first statement
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

theorem prop_2_11_exists (W : Weights) :
    ∃ ℓ r : ℕ, 1 ≤ ℓ ∧ 1 ≤ r ∧ ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 1 ≤ n k) ∧
      ∃ c₁ c₂ α : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ k, ENNReal.ofReal (c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α))) ≤ W.lawZ (coneEvent (n k) ℓ r) :=

  by exact BipolarBusemann.Internal.prop_2_11_exists W

end BipolarBusemann

end

end
