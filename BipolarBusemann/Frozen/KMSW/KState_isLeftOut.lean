/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.KMSW.KState_outerCycle
public import BipolarBusemann.Frozen.KMSW.KState_phi_opt
public import BipolarBusemann.Frozen.KMSW.KState_presentFwd
public import BipolarBusemann.Frozen.KMSW.KState_leftNb

/-!
# `KState.isLeftOut`: The present outgoing dart `d` is the leftmost outgoing dart at its vertex
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def KState.isLeftOut (s : KState) (d : ℕ) : Bool :=
  s.presentFwd d && (decide (d ∈ s.outerCycle) ||
    match s.leftNb d with | some n => n == d || !(s.presentFwd n) | none => false)

end BipolarBusemann

end

end
