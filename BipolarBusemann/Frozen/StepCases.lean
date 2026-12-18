module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.Step_vec
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_c
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.KMSW.KState_stepEast
public import BipolarBusemann.Frozen.KMSW.KState_stepFace

/-! These definitions are grouped so that Lean shares the same pattern-matching
helpers here and in the single-file statement module. -/
@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace BipolarBusemann

def Weights.nuMass (W : Weights) : Step → ℝ≥0∞
  | .east => W.c
  | .face x y => W.c * (W.ω y.succPNat x.succPNat : ℝ≥0∞)

def KState.step (s : KState) : Step → KState
  | .east => s.stepEast
  | .face x y => s.stepFace x y

end BipolarBusemann
end
end
