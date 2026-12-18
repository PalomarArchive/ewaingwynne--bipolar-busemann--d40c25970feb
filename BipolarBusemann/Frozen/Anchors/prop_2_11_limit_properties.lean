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
public import BipolarBusemann.Frozen.Infinite.Vtx
public import BipolarBusemann.Frozen.Infinite.instQuiverVtx
public import BipolarBusemann.Frozen.Local.LocalMap
public import BipolarBusemann.Frozen.Local.ballOfPlane
public import BipolarBusemann.Frozen.Local.LocalMap_IsLocallyPlanar
public import BipolarBusemann.Frozen.Local.LocalMap_IsInfinite
import BipolarBusemann.Internal.Anchors.prop_2_11_limit_properties

/-!
# `prop_2_11_limit_properties`: Proposition 2.11, third statement
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

theorem prop_2_11_limit_properties (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, (∃ x : LocalMap, ballOfPlane ξ 0 = some x ∧ x.IsLocallyPlanar ∧ x.IsInfinite) ∧
      (∀ v : Vtx ξ, (∃ w : Vtx ξ, Nonempty (w ⟶ v)) ∧ (∃ w : Vtx ξ, Nonempty (v ⟶ w))) ∧
      (∀ (v : Vtx ξ) (p : Quiver.Path v v), p.length = 0) :=

  by exact BipolarBusemann.Internal.prop_2_11_limit_properties W

end BipolarBusemann

end

end
