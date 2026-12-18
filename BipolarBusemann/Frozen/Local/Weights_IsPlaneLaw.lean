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
public import BipolarBusemann.Frozen.Local.BallClass
public import BipolarBusemann.Frozen.Local.LocalMap
public import BipolarBusemann.Frozen.Local.LocalMap_ball
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceLocalMap
public import BipolarBusemann.Frozen.Local.ballOfPlane

/-!
# `Weights.IsPlaneLaw`: `μ` is the law of the rooted whole-plane map
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def Weights.IsPlaneLaw (W : Weights) (μ : Measure LocalMap) : Prop :=
  ∀ (r : ℕ) (c : BallClass), μ {x : LocalMap | x.ball r = c} =
    W.lawZ {ξ : ℤ → Step | ∃ x : LocalMap, ballOfPlane ξ 0 = some x ∧ x.ball r = c}

end BipolarBusemann

end

end
