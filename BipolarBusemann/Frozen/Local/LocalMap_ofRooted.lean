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
public import BipolarBusemann.Frozen.Local.RestrictRel
public import BipolarBusemann.Frozen.Local.LocalMap

/-!
# `LocalMap.ofRooted`: The ball sequence of a finite rooted flagged rotation system
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def LocalMap.ofRooted {D : Type} [Fintype D] [DecidableEq D] (A : RFMapOn D) : LocalMap :=
  ⟨fun r => ballCls A r, fun _ => ⟨D, inferInstance, inferInstance, A, rfl, rfl⟩⟩

end BipolarBusemann

end

end
