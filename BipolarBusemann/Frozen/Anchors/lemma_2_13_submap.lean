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
public import BipolarBusemann.Frozen.Infinite.betaL
public import BipolarBusemann.Frozen.Infinite.betaR
public import BipolarBusemann.Frozen.Infinite.faceLeftOf
public import BipolarBusemann.Frozen.Infinite.faceRightOf
public import BipolarBusemann.Frozen.Infinite.LeftFacesPlane
public import BipolarBusemann.Frozen.Infinite.RightFacesPlane
public import BipolarBusemann.Frozen.Infinite.pathTimes
import BipolarBusemann.Internal.Anchors.lemma_2_13_submap

/-!
# `lemma_2_13_submap`
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

theorem lemma_2_13_submap (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ,
      LeftFacesPlane ξ (pathTimes ξ n) = {j | n < j ∧ ξ j ≠ Step.east} ∧
      RightFacesPlane ξ (pathTimes ξ n) = {j | j ≤ n ∧ ξ j ≠ Step.east} ∧
      {t : ℤ | n ≤ t} = {t | (t = n ∨ ∃ k : ℕ+, betaR ξ n k = some t) ∨
        ((¬ ∃ k : ℕ+, betaL ξ n k = some t) ∧ ∃ j ∈ LeftFacesPlane ξ (pathTimes ξ n),
          faceLeftOf ξ t = some j ∨ faceRightOf ξ t = some j)} ∧
      {t : ℤ | t ≤ n} = {t | (t = n ∨ ∃ k : ℕ+, betaL ξ n k = some t) ∨
        ((¬ ∃ k : ℕ+, betaR ξ n k = some t) ∧ ∃ j ∈ RightFacesPlane ξ (pathTimes ξ n),
          faceLeftOf ξ t = some j ∨ faceRightOf ξ t = some j)} ∧
      (∀ (k : ℕ+) (t : ℤ), betaL ξ n k = some t → t < n) ∧
      (∀ (k : ℕ+) (t : ℤ), betaR ξ n k = some t → n < t) :=

  by exact BipolarBusemann.Internal.lemma_2_13_submap W

end BipolarBusemann

end

end
