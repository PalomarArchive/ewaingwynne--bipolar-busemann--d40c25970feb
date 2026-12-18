/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Local.RFMapOn
public import BipolarBusemann.Frozen.Local.BallClass
public import BipolarBusemann.Frozen.Local.ballCls

/-!
# `RestrictRel`: `x` and `y` are the radius-`r` and radius-
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def RestrictRel (r : ℕ) (x y : BallClass) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (A : RFMapOn D), ballCls A r = x ∧ ballCls A (r + 1) = y

end BipolarBusemann

end

end
