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
public import BipolarBusemann.Frozen.Walk.Weights_nu
public import BipolarBusemann.Frozen.Walk.partSum
public import BipolarBusemann.Frozen.Infinite.Weights_U

/-!
# `IsQuadrantLaw`: `μ` is the law of the first `n` steps of the walk
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def IsQuadrantLaw (W : Weights) (x : ℕ) (μ : Measure (ℕ → Step)) : Prop :=
  ∀ w : List Step, μ {ζ | ∀ i (h : i < w.length), ζ i = w[i]} =
    if ∀ j ≤ w.length, 0 ≤ (x : ℤ) + (partSum w j).1 then
      (w.map fun s => W.nu {s}).prod * (W.U (((x : ℤ) + (partSum w w.length).1).toNat : ℝ≥0) / W.U (x : ℝ≥0))
    else 0

end BipolarBusemann

end

end
