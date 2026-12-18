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
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.endId

/-!
# `Glue`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def Glue (ξ : ℤ → Step) (p q : ℤ × Bool) : Prop :=
  ∃ a : ℤ, a ≤ min p.1 q.1 ∧
    endId (shiftSeq ξ a) (p.1 - a).toNat p.2 = endId (shiftSeq ξ a) (q.1 - a).toNat q.2

end BipolarBusemann

end

end
