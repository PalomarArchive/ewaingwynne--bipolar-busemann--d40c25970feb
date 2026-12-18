/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Maps.MapWM
public import BipolarBusemann.Frozen.Maps.MapWM_mk

/-!
# `MapWM.ofRel`: The class of finite maps with missing edges singled out by a relation on representatives
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def MapWM.ofRel (R : (N : ℕ) → DirectedMapWithMissing (Fin N) → Prop) : Option MapWM := by
  classical
  exact if h : ∃! c : MapWM, ∃ (N : ℕ) (M : DirectedMapWithMissing (Fin N))
      (hM : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic), R N M ∧ MapWM.mk M hM = c
    then some h.choose else none

end BipolarBusemann

end

end
