/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Maps.IsMnLR
public import BipolarBusemann.Frozen.Maps.Rep
public import BipolarBusemann.Frozen.Maps.isoSetoid
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Maps.MAll

/-!
# `MAll.ofRel`: The finite bipolar class singled out by a relation on representatives
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def MAll.ofRel (R : (N : ℕ) → DirectedMapWithMissing (Fin N) → Prop) : Option MAll := by
  classical
  exact if h : ∃! x : MAll, ∃ M : Rep x.1 x.2.1 x.2.2.1,
      x.2.2.2 = Quotient.mk (isoSetoid _ _ _) M ∧ R (2 * x.1) M.1
    then some h.choose else none

end BipolarBusemann

end

end
