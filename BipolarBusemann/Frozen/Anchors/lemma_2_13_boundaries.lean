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
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.Infinite.evLim
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.stage
public import BipolarBusemann.Frozen.Infinite.lamId
public import BipolarBusemann.Frozen.Infinite.betaL
public import BipolarBusemann.Frozen.Infinite.betaR
public import BipolarBusemann.Frozen.Infinite.planeEdgeTime
public import BipolarBusemann.Frozen.Infinite.ulTimes
public import BipolarBusemann.Frozen.Infinite.urTimes
public import BipolarBusemann.Frozen.Infinite.lrTimes
import BipolarBusemann.Internal.Anchors.lemma_2_13_boundaries

/-!
# `lemma_2_13_boundaries`
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

theorem lemma_2_13_boundaries (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ,
      (Monotone (fun j : ℕ => {e : ℕ | e ∈ (stage ξ n j).LL}) ∧
        (∀ j : ℕ, lamId (shiftSeq ξ n) 0 ∉ (stage ξ n j).LL) ∧
        (∀ k : ℕ, ∀ᶠ j in atTop, k ≤ (stage ξ n j).LL.length) ∧ (∀ k : ℕ+, ∃ t : ℤ, betaL ξ n k = some t)) ∧
      ((∀ a a' : ℤ, a' ≤ a → a ≤ n → urTimes ξ a (n - a).toNat ⊆ urTimes ξ a' (n - a').toNat) ∧ (∀ a : ℤ, a ≤ n → n ∉ urTimes ξ a (n - a).toNat) ∧
        {t | ∃ a ≤ n, t ∈ urTimes ξ a (n - a).toNat} = {t | ∃ k : ℕ+, betaR ξ n k = some t}) ∧
      ((∀ j j' : ℕ, j ≤ j' → lrTimes ξ n j ⊆ lrTimes ξ n j') ∧
        (∀ j : ℕ, (lrTimes ξ n j).Nonempty → n ∈ lrTimes ξ n j) ∧
        {t | ∃ j : ℕ, t ∈ lrTimes ξ n j} = {t | t = n ∨ ∃ k : ℕ+, betaR ξ n k = some t}) ∧
      ((∀ a a' : ℤ, a' ≤ a → a ≤ n → ulTimes ξ a (n - a).toNat ⊆ ulTimes ξ a' (n - a').toNat) ∧
        (∀ a : ℤ, a ≤ n → (ulTimes ξ a (n - a).toNat).Nonempty → n ∈ ulTimes ξ a (n - a).toNat) ∧
        {t | ∃ a ≤ n, t ∈ ulTimes ξ a (n - a).toNat} = {t | t = n ∨ ∃ k : ℕ+, betaL ξ n k = some t}) ∧
      ((∀ a : ℤ, a ≤ n → ∀ e ∈ (stage ξ a (n - a).toNat).UR,
        ∃ t, evLim (fun k => planeEdgeTime ξ a k e) = some t) ∧
      (∀ k : ℕ+, ∀ᶠ j in atTop, ∃ e, (stage ξ n j).LL.reverse[(k : ℕ) - 1]? = some e) ∧
      (∀ k : ℕ+, ∀ t : ℤ, betaL ξ n k = some t → ∀ᶠ a in atBot,
        ((stage ξ a (n - a).toNat).UL.reverse[(k : ℕ)]?).bind (planeEdgeTime ξ a (n - a).toNat) = some t)) :=

  by exact BipolarBusemann.Internal.lemma_2_13_boundaries W

end BipolarBusemann

end

end
